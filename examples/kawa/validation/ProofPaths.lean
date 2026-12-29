import KAWASection35
import Lean.Util.FoldConsts

/-! # Verify proof-term paths from all five applications to Theorem 3.1 -/

open Lean Elab Command

set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let target := ``KAWA.flowTime_eq_classTime
  for root in [``KAWA.Uni.example_3_12, ``KAWA.Uni.example_3_13, ``KAWA.Uni.example_3_14,
      ``KAWA.SphereProduct.product_flow, ``KAWA.Ruled.blowup_flow] do
    let mut seen : NameSet := {}
    let mut q := #[[root]]
    let mut ok := false
    for _ in [:40] do
      let mut next : Array (List Name) := #[]
      for path in q do
        let some n := path.head? | continue
        if n == target then
          logInfo (String.intercalate " → " (path.reverse.map Name.toString))
          ok := true
          break
        if seen.contains n then continue
        seen := seen.insert n
        let some ci := env.find? n | continue
        let some v := ci.value? (allowOpaque := true) | continue
        for dep in v.getUsedConstants do
          if !seen.contains dep && (dep.toString.contains "KAWA") then
            next := next.push (dep :: path)
      if ok || next.isEmpty then break
      q := next
    unless ok do throwError "No proof-term path from {root} to {target}"
