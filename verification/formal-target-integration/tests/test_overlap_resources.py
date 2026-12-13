"""Resource-policy regressions: distinguish failed research from failed execution."""
import sys
from pathlib import Path
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import overlap_diagnostics as diag

class ResourcePolicyTests(unittest.TestCase):
    def test_budget_reserves_host_headroom(self):
        self.assertEqual(diag.memory_budget(16000),12800)
        self.assertEqual(diag.memory_budget(10000),7952)
        self.assertEqual(diag.memory_budget(1024),0)

    def test_memory_exception_halts_all_subsequent_attempts(self):
        result = diag.classify_failure(-6,b"lean::memory_exception: excessive memory consumption",False,False,{}, {})
        self.assertEqual(result,"resource_memory")
        gate = diag.ResourceGate()
        gate.observe("canary",result,True)
        self.assertEqual(gate.blocked,{"id":"canary","reason":"resource_memory"})
        gate.observe("later","compiler_killed")
        self.assertEqual(gate.blocked["id"],"canary")

    def test_oom_is_not_a_lean_type_error(self):
        before={"oomKills":{"runner":1}}
        after={"oomKills":{"runner":2}}
        self.assertEqual(diag.classify_failure(137,b"",False,False,before,after),"resource_oom")

    def test_canary_timeout_stops_but_individual_timeout_does_not(self):
        g=diag.ResourceGate()
        g.observe("one","timeout")
        self.assertIsNone(g.blocked)
        g.observe("canary","timeout",True)
        self.assertEqual(g.blocked["reason"],"timeout")

    def test_type_failure_does_not_block_independent_work(self):
        g=diag.ResourceGate()
        result=diag.classify_failure(1,b"error: application type mismatch",False,False,{}, {})
        self.assertEqual(result,"lean_error")
        g.observe("canary",result,True)
        self.assertIsNone(g.blocked)

    def test_no_proof_status_from_resource_result(self):
        self.assertIsNone(diag.classify_failure(0,b"",True,False,{},{}))
        self.assertEqual(diag.classify_failure(0,b"",True,True,{},{}),"untrusted_declaration")

if __name__=="__main__":
    unittest.main()
