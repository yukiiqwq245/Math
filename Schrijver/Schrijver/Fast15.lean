import Schrijver.Fast19

/-! # Small regular tournaments certified by the grouped recurrence -/
namespace Schrijver.Fast15

theorem tournament1 : tournament 1 = 1 := Fast19.tournament1
theorem tournament3 : tournament 3 = 2 := Fast19.tournament3
theorem tournament5 : tournament 5 = 24 := Fast19.tournament5
theorem tournament7 : tournament 7 = 2640 := Fast19.tournament7
theorem tournament9 : tournament 9 = 3230080 := Fast19.tournament9
theorem tournament11 : tournament 11 = 48251508480 := Fast19.tournament11
theorem tournament13 : tournament 13 = 9307700611292160 := Fast19.tournament13
theorem tournament15 : tournament 15 = 24061983498249428379648 := Fast19.tournament15

end Schrijver.Fast15
