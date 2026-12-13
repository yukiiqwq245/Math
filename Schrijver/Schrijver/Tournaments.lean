import Schrijver.Fast15

/-! # Small regular tournaments certified by the grouped recurrence -/
namespace Schrijver.Score

theorem tournament1 : tournament 1 = 1 := Fast15.tournament1
theorem tournament3 : tournament 3 = 2 := Fast15.tournament3
theorem tournament5 : tournament 5 = 24 := Fast15.tournament5
theorem tournament7 : tournament 7 = 2640 := Fast15.tournament7
theorem tournament9 : tournament 9 = 3230080 := Fast15.tournament9
theorem tournament11 : tournament 11 = 48251508480 := Fast15.tournament11
theorem tournament13 : tournament 13 = 9307700611292160 := Fast15.tournament13

end Schrijver.Score
