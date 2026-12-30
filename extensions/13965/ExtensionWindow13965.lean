import JoinWindows
namespace LocalGap287.After21959
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
theorem batch0 : Window (16 * 1650572839673 ^ 541 / 3) (16 * 414776383949 ^ 569 / 3) := by
  apply covers_sound [
    ⟨1653370463873,541,3,(.more 2 1 7 .one (.more 43 3 1 (.more 2 1 1 .one (.more 3 2 1 (.more 2 1 1 .one .one) (.more 7 3 1 (.more 2 1 1 .one (.more 3 2 1 (.more 2 1 1 .one .one) .one)) .one))) (.more 47 5 1 (.more 2 1 1 .one (.more 23 5 1 (.more 2 1 1 .one (.more 11 2 1 (.more 2 1 1 .one (.more 5 2 1 (.more 2 1 2 .one .one) .one)) .one)) .one)) (.more 73 5 1 (.more 2 1 3 .one (.more 3 2 2 (.more 2 1 1 .one .one) .one)) (.more 87553 5 1 (.more 2 1 9 .one (.more 3 2 2 (.more 2 1 1 .one .one) (.more 19 2 1 (.more 2 1 1 .one (.more 3 2 2 (.more 2 1 1 .one .one) .one)) .one))) .one)))))⟩,
    ⟨414776383949,569,2,(.more 2 1 2 .one (.more 359 7 1 (.more 2 1 1 .one (.more 179 2 1 (.more 2 1 1 .one (.more 89 3 1 (.more 2 1 3 .one (.more 11 2 1 (.more 2 1 1 .one (.more 5 2 1 (.more 2 1 2 .one .one) .one)) .one)) .one)) .one)) (.more 288841493 2 1 (.more 2 1 2 .one (.more 17 3 1 (.more 2 1 4 .one .one) (.more 43 3 1 (.more 2 1 1 .one (.more 3 2 1 (.more 2 1 1 .one .one) (.more 7 3 1 (.more 2 1 1 .one (.more 3 2 1 (.more 2 1 1 .one .one) .one)) .one))) (.more 173 2 1 (.more 2 1 2 .one (.more 43 3 1 (.more 2 1 1 .one (.more 3 2 1 (.more 2 1 1 .one .one) (.more 7 3 1 (.more 2 1 1 .one (.more 3 2 1 (.more 2 1 1 .one .one) .one)) .one))) .one)) (.more 571 3 1 (.more 2 1 1 .one (.more 3 2 1 (.more 2 1 1 .one .one) (.more 5 2 1 (.more 2 1 2 .one .one) (.more 19 2 1 (.more 2 1 1 .one (.more 3 2 2 (.more 2 1 1 .one .one) .one)) .one)))) .one))))) .one)))⟩]
  decide +kernel
#print axioms batch0
theorem certifiedFromPrior
    (priorCertificate : BoundedQuestion (16 * 1650572839673 ^ 541 / 3)) :
    BoundedQuestion (16 * 414776383949 ^ 569 / 3) := by
  have prior : Window 0 (16 * 1650572839673 ^ 541 / 3) := by
    intro k hk s hs ha hsum _ hmax
    exact priorCertificate k hk s hs ha hsum hmax
  exact finish (Window.join prior batch0)
#print axioms certifiedFromPrior
theorem throughPowerFromPrior
    (priorCertificate : BoundedQuestion (16 * 1650572839673 ^ 541 / 3)) :
    BoundedQuestion (2 ^ 21962) := by
  intro k hk s hs ha hsum hhi
  apply certifiedFromPrior priorCertificate k hk s hs ha hsum
  exact hhi.trans (by decide +kernel)
#print axioms throughPowerFromPrior
end LocalGap287.After21959
