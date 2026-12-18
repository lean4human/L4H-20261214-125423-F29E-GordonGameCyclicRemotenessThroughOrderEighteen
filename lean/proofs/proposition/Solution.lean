import Target
import GordonRemoteOrders

/-!
Optimal duration of cyclic Gordon games of orders ten through eighteen
(Tong Niu, Section 5.2). For each order the helper `GordonRemote.orderN` proves
both deadline statements from kernel-checked strategy certificates over a bit-mask
model of `gordonWinsBy`; see `Modules/GordonRemoteCore.lean` and
`Modules/GordonRemoteBridge.lean`.
-/

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop gordonCyclicRemoteness
  intro n h10 h18
  interval_cases n
  · exact GordonRemote.order10
  · exact GordonRemote.order11
  · exact GordonRemote.order12
  · exact GordonRemote.order13
  · exact GordonRemote.order14
  · exact GordonRemote.order15
  · exact GordonRemote.order16
  · exact GordonRemote.order17
  · exact GordonRemote.order18
