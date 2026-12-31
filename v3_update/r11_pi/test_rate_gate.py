"""Offline submission-policy tests. No CLI invocation, credentials or actual delays."""
from contextlib import redirect_stdout
import io,json,os,sys,tempfile,unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch
import rate_gate


class GateTests(unittest.TestCase):
    def setUp(self):
        home=Path.cwd()
        self.tmp=tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent)
        self.addCleanup(self.tmp.cleanup)
        os.chdir(self.tmp.name); self.addCleanup(os.chdir,home)
        Path('runs/a').mkdir(parents=True)
        self.clock=1000; self.calls=[]; self.delays=[]
        self.args=['run','--slug','code72-r11pi','--no-internet','--wait','--timeout','999','--output-dir','out','job.py']

    def submit(self,tag,outcomes):
        def delay(d):self.delays.append(d);self.clock+=d
        def run(cmd,stdout,stderr):
            self.calls.append(cmd)
            answer=outcomes.pop(0);stdout.write(answer)
            return SimpleNamespace(returncode=int(answer!='ok'))
        with patch.object(sys,'argv',['gate','runs/'+tag,*self.args]), \
             patch.object(rate_gate.subprocess,'run',side_effect=run), \
             patch.object(rate_gate.time,'time',side_effect=lambda:self.clock), \
             patch.object(rate_gate.time,'sleep',side_effect=delay), \
             patch.object(rate_gate.random.SystemRandom,'randint',return_value=37) as jitter, \
             redirect_stdout(io.StringIO()):
            rc=rate_gate.main()
            jitter.assert_called_with(30,90)
            return rc

    def test_backoff_and_persistence(self):
        limited='429 Client Error: Too Many Requests for url: SaveKernel'
        self.assertEqual(self.submit('a',[limited]*4),1)
        self.assertEqual(self.delays,[37,127,217,337])
        Path('runs/b').mkdir()
        self.clock+=25
        self.assertEqual(self.submit('b',['ok']),0)
        self.assertEqual(self.delays[-1],312)
        self.assertEqual(self.calls,[['kaggle-wrap',*self.args]]*5)
        self.assertEqual(json.loads(Path('runs/kaggle-backoff.json').read_text())['count'],0)

    def test_no_retry_on_download_error(self):
        self.assertEqual(self.submit('a',['429 Client Error: download failed']),1)
        self.assertEqual(len(self.calls),1)

    def test_reject_unapproved(self):
        safe=self.args
        for bad in (safe+['--public'],[k for k in safe if k!='--no-internet'],
                    [s if s!='code72-r11pi' else 'another-slug' for s in safe]):
            self.args=bad
            with self.assertRaises(AssertionError):self.submit('a',['ok'])
        self.assertEqual(self.calls,[])


if __name__=='__main__':unittest.main()
