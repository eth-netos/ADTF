ONLY HUMANS MAY EDIT THIS FILE

# ADTF Simulator and Verification Setup

This file describes the planned Lean setup.
It is worded as if everything was already implemented, even though it isn't and it's just a plan at the moment.


To test the simulator, it might be helpful to save the result of running `#eval` on long-running evaluation tasks. The `eval%` keyword defined in `src/lean/ADTF/Util/EvalInExpr.lean` can be used for this, e.g.:

```
def foo : Nat := eval% 2 + 3
#print foo   -- def foo : Nat := 5
```

