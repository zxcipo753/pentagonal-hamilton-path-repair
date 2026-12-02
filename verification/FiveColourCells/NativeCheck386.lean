import NativeCell
theorem checked386 : NativeCell.cell 3 4 86 4096 1 = true := by native_decide
#print axioms checked386
