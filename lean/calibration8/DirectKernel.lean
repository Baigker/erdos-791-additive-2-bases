import FixtureData
import Product11
import Product12
import Product13
import Product14
import Product16
import Product18
import Product19
import Product22
import Product24
import Product28
import Product29
import Product35
import Product38
import Product39
import Product42
open TwoBasisV2
namespace ActualV2
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem ok0 : checkTree p b0 t0=true := by
  change checkLeafA p b0 0 8=true
  rfl
theorem ok1 : checkTree p b1 t1=true := by
  exact ok0
theorem ok2 : checkTree p b2 t2=true := by
  change checkLeafA p b2 0 8=true
  rfl
theorem ok3 : checkTree p b3 t3=true := by
  exact ok2
theorem ok4 : checkTree p b4 t4=true := by
  change ((checkSplit p b4 2 621 && checkTree p (leftBox p.m b4 2 621) t1) && checkTree p (rightBox p.m b4 2 621) t3) = true
  have l : leftBox p.m b4 2 621 = b1 := by rfl
  have h : rightBox p.m b4 2 621 = b3 := by rfl
  rw [l,h,ok1,ok3,show checkSplit p b4 2 621=true by decide] <;> rfl
theorem ok5 : checkTree p b5 t5=true := by
  change checkLeafA p b5 0 8=true
  rfl
theorem ok6 : checkTree p b6 t6=true := by
  exact ok5
theorem ok7 : checkTree p b7 t7=true := by
  change checkLeafA p b7 0 8=true
  rfl
theorem ok8 : checkTree p b8 t8=true := by
  exact ok7
theorem ok9 : checkTree p b9 t9=true := by
  change ((checkSplit p b9 2 621 && checkTree p (leftBox p.m b9 2 621) t6) && checkTree p (rightBox p.m b9 2 621) t8) = true
  have l : leftBox p.m b9 2 621 = b6 := by rfl
  have h : rightBox p.m b9 2 621 = b8 := by rfl
  rw [l,h,ok6,ok8,show checkSplit p b9 2 621=true by decide] <;> rfl
theorem ok10 : checkTree p b10 t10=true := by
  change ((checkSplit p b10 3 749 && checkTree p (leftBox p.m b10 3 749) t4) && checkTree p (rightBox p.m b10 3 749) t9) = true
  have l : leftBox p.m b10 3 749 = b4 := by rfl
  have h : rightBox p.m b10 3 749 = b9 := by rfl
  rw [l,h,ok4,ok9,show checkSplit p b10 3 749=true by decide] <;> rfl
theorem ok11 : checkTree p b11 t11=true := by
  exact strictProduct11
theorem ok12 : checkTree p b12 t12=true := by
  exact strictProduct12
theorem ok13 : checkTree p b13 t13=true := by
  exact strictProduct13
theorem ok14 : checkTree p b14 t14=true := by
  exact strictProduct14
theorem ok15 : checkTree p b15 t15=true := by
  change ((checkSplit p b15 4 910 && checkTree p (leftBox p.m b15 4 910) t13) && checkTree p (rightBox p.m b15 4 910) t14) = true
  have l : leftBox p.m b15 4 910 = b13 := by rfl
  have h : rightBox p.m b15 4 910 = b14 := by rfl
  rw [l,h,ok13,ok14,show checkSplit p b15 4 910=true by decide] <;> rfl
theorem ok16 : checkTree p b16 t16=true := by
  exact strictProduct16
theorem ok17 : checkTree p b17 t17=true := by
  change ((checkSplit p b17 2 566 && checkTree p (leftBox p.m b17 2 566) t15) && checkTree p (rightBox p.m b17 2 566) t16) = true
  have l : leftBox p.m b17 2 566 = b15 := by rfl
  have h : rightBox p.m b17 2 566 = b16 := by rfl
  rw [l,h,ok15,ok16,show checkSplit p b17 2 566=true by decide] <;> rfl
theorem ok18 : checkTree p b18 t18=true := by
  exact strictProduct18
theorem ok19 : checkTree p b19 t19=true := by
  exact strictProduct19
theorem ok20 : checkTree p b20 t20=true := by
  change ((checkSplit p b20 3 659 && checkTree p (leftBox p.m b20 3 659) t18) && checkTree p (rightBox p.m b20 3 659) t19) = true
  have l : leftBox p.m b20 3 659 = b18 := by rfl
  have h : rightBox p.m b20 3 659 = b19 := by rfl
  rw [l,h,ok18,ok19,show checkSplit p b20 3 659=true by decide] <;> rfl
theorem ok21 : checkTree p b21 t21=true := by
  change ((checkSplit p b21 1 402 && checkTree p (leftBox p.m b21 1 402) t17) && checkTree p (rightBox p.m b21 1 402) t20) = true
  have l : leftBox p.m b21 1 402 = b17 := by rfl
  have h : rightBox p.m b21 1 402 = b20 := by rfl
  rw [l,h,ok17,ok20,show checkSplit p b21 1 402=true by decide] <;> rfl
theorem ok22 : checkTree p b22 t22=true := by
  exact strictProduct22
theorem ok23 : checkTree p b23 t23=true := by
  change ((checkSplit p b23 3 692 && checkTree p (leftBox p.m b23 3 692) t21) && checkTree p (rightBox p.m b23 3 692) t22) = true
  have l : leftBox p.m b23 3 692 = b21 := by rfl
  have h : rightBox p.m b23 3 692 = b22 := by rfl
  rw [l,h,ok21,ok22,show checkSplit p b23 3 692=true by decide] <;> rfl
theorem ok24 : checkTree p b24 t24=true := by
  exact strictProduct24
theorem ok25 : checkTree p b25 t25=true := by
  change ((checkSplit p b25 1 444 && checkTree p (leftBox p.m b25 1 444) t23) && checkTree p (rightBox p.m b25 1 444) t24) = true
  have l : leftBox p.m b25 1 444 = b23 := by rfl
  have h : rightBox p.m b25 1 444 = b24 := by rfl
  rw [l,h,ok23,ok24,show checkSplit p b25 1 444=true by decide] <;> rfl
theorem ok26 : checkTree p b26 t26=true := by
  change ((checkSplit p b26 5 976 && checkTree p (leftBox p.m b26 5 976) t12) && checkTree p (rightBox p.m b26 5 976) t25) = true
  have l : leftBox p.m b26 5 976 = b12 := by rfl
  have h : rightBox p.m b26 5 976 = b25 := by rfl
  rw [l,h,ok12,ok25,show checkSplit p b26 5 976=true by decide] <;> rfl
theorem ok27 : checkTree p b27 t27=true := by
  change ((checkSplit p b27 6 996 && checkTree p (leftBox p.m b27 6 996) t11) && checkTree p (rightBox p.m b27 6 996) t26) = true
  have l : leftBox p.m b27 6 996 = b11 := by rfl
  have h : rightBox p.m b27 6 996 = b26 := by rfl
  rw [l,h,ok11,ok26,show checkSplit p b27 6 996=true by decide] <;> rfl
theorem ok28 : checkTree p b28 t28=true := by
  exact strictProduct28
theorem ok29 : checkTree p b29 t29=true := by
  exact strictProduct29
theorem ok30 : checkTree p b30 t30=true := by
  change ((checkSplit p b30 3 692 && checkTree p (leftBox p.m b30 3 692) t28) && checkTree p (rightBox p.m b30 3 692) t29) = true
  have l : leftBox p.m b30 3 692 = b28 := by rfl
  have h : rightBox p.m b30 3 692 = b29 := by rfl
  rw [l,h,ok28,ok29,show checkSplit p b30 3 692=true by decide] <;> rfl
theorem ok31 : checkTree p b31 t31=true := by
  change checkLeafA p b31 5 8=true
  rfl
theorem ok32 : checkTree p b32 t32=true := by
  change ((checkSplit p b32 1 444 && checkTree p (leftBox p.m b32 1 444) t30) && checkTree p (rightBox p.m b32 1 444) t31) = true
  have l : leftBox p.m b32 1 444 = b30 := by rfl
  have h : rightBox p.m b32 1 444 = b31 := by rfl
  rw [l,h,ok30,ok31,show checkSplit p b32 1 444=true by decide] <;> rfl
theorem ok33 : checkTree p b33 t33=true := by
  change ((checkSplit p b33 4 948 && checkTree p (leftBox p.m b33 4 948) t27) && checkTree p (rightBox p.m b33 4 948) t32) = true
  have l : leftBox p.m b33 4 948 = b27 := by rfl
  have h : rightBox p.m b33 4 948 = b32 := by rfl
  rw [l,h,ok27,ok32,show checkSplit p b33 4 948=true by decide] <;> rfl
theorem ok34 : checkTree p b34 t34=true := by
  exact ok33
theorem ok35 : checkTree p b35 t35=true := by
  exact strictProduct35
theorem ok36 : checkTree p b36 t36=true := by
  exact ok35
theorem ok37 : checkTree p b37 t37=true := by
  change ((checkSplit p b37 2 621 && checkTree p (leftBox p.m b37 2 621) t34) && checkTree p (rightBox p.m b37 2 621) t36) = true
  have l : leftBox p.m b37 2 621 = b34 := by rfl
  have h : rightBox p.m b37 2 621 = b36 := by rfl
  rw [l,h,ok34,ok36,show checkSplit p b37 2 621=true by decide] <;> rfl
theorem ok38 : checkTree p b38 t38=true := by
  exact strictProduct38
theorem ok39 : checkTree p b39 t39=true := by
  exact strictProduct39
theorem ok40 : checkTree p b40 t40=true := by
  change ((checkSplit p b40 5 948 && checkTree p (leftBox p.m b40 5 948) t38) && checkTree p (rightBox p.m b40 5 948) t39) = true
  have l : leftBox p.m b40 5 948 = b38 := by rfl
  have h : rightBox p.m b40 5 948 = b39 := by rfl
  rw [l,h,ok38,ok39,show checkSplit p b40 5 948=true by decide] <;> rfl
theorem ok41 : checkTree p b41 t41=true := by
  exact ok40
theorem ok42 : checkTree p b42 t42=true := by
  exact strictProduct42
theorem ok43 : checkTree p b43 t43=true := by
  exact ok42
theorem ok44 : checkTree p b44 t44=true := by
  change ((checkSplit p b44 2 621 && checkTree p (leftBox p.m b44 2 621) t41) && checkTree p (rightBox p.m b44 2 621) t43) = true
  have l : leftBox p.m b44 2 621 = b41 := by rfl
  have h : rightBox p.m b44 2 621 = b43 := by rfl
  rw [l,h,ok41,ok43,show checkSplit p b44 2 621=true by decide] <;> rfl
theorem ok45 : checkTree p b45 t45=true := by
  change ((checkSplit p b45 3 758 && checkTree p (leftBox p.m b45 3 758) t37) && checkTree p (rightBox p.m b45 3 758) t44) = true
  have l : leftBox p.m b45 3 758 = b37 := by rfl
  have h : rightBox p.m b45 3 758 = b44 := by rfl
  rw [l,h,ok37,ok44,show checkSplit p b45 3 758=true by decide] <;> rfl
theorem ok46 : checkTree p b46 t46=true := by
  change ((checkSplit p b46 4 873 && checkTree p (leftBox p.m b46 4 873) t10) && checkTree p (rightBox p.m b46 4 873) t45) = true
  have l : leftBox p.m b46 4 873 = b10 := by rfl
  have h : rightBox p.m b46 4 873 = b45 := by rfl
  rw [l,h,ok10,ok45,show checkSplit p b46 4 873=true by decide] <;> rfl
theorem ok47 : checkTree p b47 t47=true := by
  exact ok46
theorem actualRoot : checkRoot p b47=true := by decide
theorem actualCalibrationGrid : ExtGridUpper 8 49 100 999 1000 := checkTree_sound actualRoot ok47
theorem actualCalibrationAsymptotic (e : Nat) (he : 0<e) : ∃ K, ∀ (a : List Nat) (n : Nat), K≤a.length → Covers a n → 100*e*n ≤ (49*e+100)*a.length^2 := certified_asymptotic actualRoot ok47 e he
#print axioms actualCalibrationGrid
#print axioms actualCalibrationAsymptotic
end ActualV2
