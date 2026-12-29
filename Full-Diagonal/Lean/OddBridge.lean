import OddMiddle
/- First members of each progression before the symbolic charts apply. -/
namespace Earlier.OddSetup
set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

def limit : Branch → Nat
 | .neA | .neB | .swB => 3
 | .swA => 46

def bridgeRows : Branch → List (Nat × Pt)
 | .neA => [
    (938288,-2,2),
    (969072,-2,2),
    (1000272,-2,2)]
 | .neB => [
    (939224,-2,2),
    (970008,-2,2),
    (1001416,-2,2)]
 | .swA => [
    (1242800,-2,-2),
    (1277536,-2,-2),
    (1312792,-2,-2),
    (1348464,-2,-2),
    (1384760,-2,-2),
    (1421576,-2,-2),
    (1458808,-2,-2),
    (1496560,-2,-2),
    (1534936,-2,-2),
    (1573728,-2,-2),
    (1613040,-2,-2),
    (1652872,-2,-2),
    (1693224,-2,-2),
    (1734096,-2,-2),
    (1775488,-2,-2),
    (1817400,-2,-2),
    (1859728,-2,-2),
    (1902680,-2,-2),
    (1946152,-2,-2),
    (1990040,-2,-2),
    (2034448,-2,-2),
    (2079480,-2,-2),
    (2124928,-2,-2),
    (2170896,-2,-2),
    (2217384,-2,-2),
    (2264392,-2,-2),
    (2311920,-2,-2),
    (2359968,-2,-2),
    (2408536,-2,-2),
    (2457520,-2,-2),
    (2507128,-2,-2),
    (2557256,-2,-2),
    (2607800,-2,-2),
    (2658864,-2,-2),
    (2710552,-2,-2),
    (2762656,-2,-2),
    (2815280,-2,-2),
    (2868424,-2,-2),
    (2922088,-2,-2),
    (2976272,-2,-2),
    (3030976,-2,-2),
    (3086200,-2,-2),
    (3141840,-2,-2),
    (3198104,-2,-2),
    (3254888,-2,-2),
    (3312088,-2,-2)]
 | .swB => [
    (1081808,-2,-2),
    (1114776,-2,-2),
    (1148368,-2,-2)]

def bridgeCheck (b : Branch) :=
 (List.range (limit b)).all fun m =>
  checkRow (xAt b m) ((bridgeRows b)[m]?.getD (0,0,0))

theorem bridge_verified (b : Branch) : bridgeCheck b = true := by
 cases b <;> native_decide

theorem bridge (b : Branch) (m : Nat) (hm : m < limit b) :
    Escapes (xAt b m) := by
 have proof := List.all_eq_true.mp (bridge_verified b) m (List.mem_range.mpr hm)
 unfold checkRow at proof
 exact ⟨_, Sprint.escape proof⟩

end Earlier.OddSetup
#check Earlier.OddSetup.bridge
#print axioms Earlier.OddSetup.bridge
