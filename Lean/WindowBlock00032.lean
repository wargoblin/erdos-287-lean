import JoinWindows
namespace LocalGap287
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
private theorem batch32 : Window (16 * 8219 ^ 3 / 3) (16 * 52541 ^ 3 / 3) := by
  apply covers_sound [
    ⟨10391,3,19,(.more 2 1 1 .one (.more 5 2 1 (.more 2 1 2 .one .one) (.more 1039 3 1 (.more 2 1 1 .one (.more 3 2 1 (.more 2 1 1 .one .one) (.more 173 2 1 (.more 2 1 2 .one (.more 43 3 1 (.more 2 1 1 .one (.more 3 2 1 (.more 2 1 1 .one .one) (.more 7 3 1 (.more 2 1 1 .one (.more 3 2 1 (.more 2 1 1 .one .one) .one)) .one))) .one)) .one))) .one)))⟩,
    ⟨13127,3,5,(.more 2 1 1 .one (.more 6563 5 1 (.more 2 1 1 .one (.more 17 3 1 (.more 2 1 4 .one .one) (.more 193 5 1 (.more 2 1 6 .one (.more 3 2 1 (.more 2 1 1 .one .one) .one)) .one))) .one))⟩,
    ⟨16451,3,7,(.more 2 1 1 .one (.more 5 2 2 (.more 2 1 2 .one .one) (.more 7 3 1 (.more 2 1 1 .one (.more 3 2 1 (.more 2 1 1 .one .one) .one)) (.more 47 5 1 (.more 2 1 1 .one (.more 23 5 1 (.more 2 1 1 .one (.more 11 2 1 (.more 2 1 1 .one (.more 5 2 1 (.more 2 1 2 .one .one) .one)) .one)) .one)) .one))))⟩,
    ⟨20981,3,2,(.more 2 1 2 .one (.more 5 2 1 (.more 2 1 2 .one .one) (.more 1049 3 1 (.more 2 1 3 .one (.more 131 2 1 (.more 2 1 1 .one (.more 5 2 1 (.more 2 1 2 .one .one) (.more 13 2 1 (.more 2 1 2 .one (.more 3 2 1 (.more 2 1 1 .one .one) .one)) .one))) .one)) .one)))⟩,
    ⟨26177,3,3,(.more 2 1 6 .one (.more 409 21 1 (.more 2 1 3 .one (.more 3 2 1 (.more 2 1 1 .one .one) (.more 17 3 1 (.more 2 1 4 .one .one) .one))) .one))⟩,
    ⟨32771,3,2,(.more 2 1 1 .one (.more 5 2 1 (.more 2 1 2 .one .one) (.more 29 2 1 (.more 2 1 2 .one (.more 7 3 1 (.more 2 1 1 .one (.more 3 2 1 (.more 2 1 1 .one .one) .one)) .one)) (.more 113 3 1 (.more 2 1 4 .one (.more 7 3 1 (.more 2 1 1 .one (.more 3 2 1 (.more 2 1 1 .one .one) .one)) .one)) .one))))⟩,
    ⟨41579,3,2,(.more 2 1 1 .one (.more 20789 2 1 (.more 2 1 2 .one (.more 5197 7 1 (.more 2 1 2 .one (.more 3 2 1 (.more 2 1 1 .one .one) (.more 433 5 1 (.more 2 1 4 .one (.more 3 2 3 (.more 2 1 1 .one .one) .one)) .one))) .one)) .one))⟩,
    ⟨52541,3,2,(.more 2 1 2 .one (.more 5 2 1 (.more 2 1 2 .one .one) (.more 37 2 1 (.more 2 1 2 .one (.more 3 2 2 (.more 2 1 1 .one .one) .one)) (.more 71 7 1 (.more 2 1 1 .one (.more 5 2 1 (.more 2 1 2 .one .one) (.more 7 3 1 (.more 2 1 1 .one (.more 3 2 1 (.more 2 1 1 .one .one) .one)) .one))) .one))))⟩]
  decide +kernel
private theorem batch40 : Window (16 * 52541 ^ 3 / 3) (16 * 330557 ^ 3 / 3) := by
  apply covers_sound [
    ⟨65609,3,3,(.more 2 1 3 .one (.more 59 2 1 (.more 2 1 1 .one (.more 29 2 1 (.more 2 1 2 .one (.more 7 3 1 (.more 2 1 1 .one (.more 3 2 1 (.more 2 1 1 .one .one) .one)) .one)) .one)) (.more 139 2 1 (.more 2 1 1 .one (.more 3 2 1 (.more 2 1 1 .one .one) (.more 23 5 1 (.more 2 1 1 .one (.more 11 2 1 (.more 2 1 1 .one (.more 5 2 1 (.more 2 1 2 .one .one) .one)) .one)) .one))) .one)))⟩,
    ⟨83267,3,2,(.more 2 1 1 .one (.more 17 3 1 (.more 2 1 4 .one .one) (.more 31 3 1 (.more 2 1 1 .one (.more 3 2 1 (.more 2 1 1 .one .one) (.more 5 2 1 (.more 2 1 2 .one .one) .one))) (.more 79 3 1 (.more 2 1 1 .one (.more 3 2 1 (.more 2 1 1 .one .one) (.more 13 2 1 (.more 2 1 2 .one (.more 3 2 1 (.more 2 1 1 .one .one) .one)) .one))) .one))))⟩,
    ⟨104087,3,5,(.more 2 1 1 .one (.more 71 7 1 (.more 2 1 1 .one (.more 5 2 1 (.more 2 1 2 .one .one) (.more 7 3 1 (.more 2 1 1 .one (.more 3 2 1 (.more 2 1 1 .one .one) .one)) .one))) (.more 733 6 1 (.more 2 1 2 .one (.more 3 2 1 (.more 2 1 1 .one .one) (.more 61 2 1 (.more 2 1 2 .one (.more 3 2 1 (.more 2 1 1 .one .one) (.more 5 2 1 (.more 2 1 2 .one .one) .one))) .one))) .one)))⟩,
    ⟨131129,3,3,(.more 2 1 3 .one (.more 37 2 1 (.more 2 1 2 .one (.more 3 2 2 (.more 2 1 1 .one .one) .one)) (.more 443 2 1 (.more 2 1 1 .one (.more 13 2 1 (.more 2 1 2 .one (.more 3 2 1 (.more 2 1 1 .one .one) .one)) (.more 17 3 1 (.more 2 1 4 .one .one) .one))) .one)))⟩,
    ⟨165551,3,7,(.more 2 1 1 .one (.more 5 2 2 (.more 2 1 2 .one .one) (.more 7 3 1 (.more 2 1 1 .one (.more 3 2 1 (.more 2 1 1 .one .one) .one)) (.more 11 2 1 (.more 2 1 1 .one (.more 5 2 1 (.more 2 1 2 .one .one) .one)) (.more 43 3 1 (.more 2 1 1 .one (.more 3 2 1 (.more 2 1 1 .one .one) (.more 7 3 1 (.more 2 1 1 .one (.more 3 2 1 (.more 2 1 1 .one .one) .one)) .one))) .one)))))⟩,
    ⟨208589,3,2,(.more 2 1 2 .one (.more 52147 2 1 (.more 2 1 1 .one (.more 3 2 2 (.more 2 1 1 .one .one) (.more 2897 3 1 (.more 2 1 4 .one (.more 181 2 1 (.more 2 1 2 .one (.more 3 2 2 (.more 2 1 1 .one .one) (.more 5 2 1 (.more 2 1 2 .one .one) .one))) .one)) .one))) .one))⟩,
    ⟨262337,3,3,(.more 2 1 6 .one (.more 4099 2 1 (.more 2 1 1 .one (.more 3 2 1 (.more 2 1 1 .one .one) (.more 683 5 1 (.more 2 1 1 .one (.more 11 2 1 (.more 2 1 1 .one (.more 5 2 1 (.more 2 1 2 .one .one) .one)) (.more 31 3 1 (.more 2 1 1 .one (.more 3 2 1 (.more 2 1 1 .one .one) (.more 5 2 1 (.more 2 1 2 .one .one) .one))) .one))) .one))) .one))⟩,
    ⟨330557,3,2,(.more 2 1 2 .one (.more 23 5 1 (.more 2 1 1 .one (.more 11 2 1 (.more 2 1 1 .one (.more 5 2 1 (.more 2 1 2 .one .one) .one)) .one)) (.more 3593 3 1 (.more 2 1 3 .one (.more 449 3 1 (.more 2 1 6 .one (.more 7 3 1 (.more 2 1 1 .one (.more 3 2 1 (.more 2 1 1 .one .one) .one)) .one)) .one)) .one)))⟩]
  decide +kernel
theorem block32 : Window (16 * 8219 ^ 3 / 3) (16 * 330557 ^ 3 / 3) := (Window.join batch32 batch40)
#print axioms block32
end LocalGap287
