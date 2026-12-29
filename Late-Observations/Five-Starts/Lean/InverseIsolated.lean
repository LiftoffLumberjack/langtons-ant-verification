import Keys
namespace Earlier.Readout
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
theorem inv_isolated_0 (u k : Int) :
    decode4 (diff .isolated u k 0) (diff .isolated u k 1) (diff .isolated u k 2) (diff .isolated u k 3) = some (answer .isolated 0 k u) := by
 have g0 : diff .isolated u k 0 = (64*k + (161)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g1 : diff .isolated u k 1 = (64*k + (-47)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g2 : diff .isolated u k 2 = (256*k + (688)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g3 : diff .isolated u k 3 = (128*k + (262)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 rw [g0,g1,g2,g3]
 unfold decode4 signature
 rw [show ((64*k + (161)):Int)%32 = 1 by omega]
 rw [show ((64*k + (-47)):Int)%32 = 17 by omega]
 rw [show ((256*k + (688)):Int)%32 = 16 by omega]
 rw [show ((128*k + (262)):Int)%32 = 6 by omega]
 change some (answer .isolated 0 (((64*k + (161)) - (161)) / 64) 0) = _
 rw [show (((64*k + (161)) - (161)) / 64) = k by omega]
 rfl

theorem inv_isolated_1 (u k : Int) :
    decode4 (diff .isolated u k 1) (diff .isolated u k 2) (diff .isolated u k 3) (diff .isolated u k 4) = some (answer .isolated 1 k u) := by
 have g0 : diff .isolated u k 1 = (64*k + (-47)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g1 : diff .isolated u k 2 = (256*k + (688)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g2 : diff .isolated u k 3 = (128*k + (262)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g3 : diff .isolated u k 4 = (64*k + (225)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 rw [g0,g1,g2,g3]
 unfold decode4 signature
 rw [show ((64*k + (-47)):Int)%32 = 17 by omega]
 rw [show ((256*k + (688)):Int)%32 = 16 by omega]
 rw [show ((128*k + (262)):Int)%32 = 6 by omega]
 rw [show ((64*k + (225)):Int)%32 = 1 by omega]
 change some (answer .isolated 1 (((64*k + (-47)) - (-47)) / 64) 0) = _
 rw [show (((64*k + (-47)) - (-47)) / 64) = k by omega]
 rfl

theorem inv_isolated_2 (u k : Int) :
    decode4 (diff .isolated u k 2) (diff .isolated u k 3) (diff .isolated u k 4) (diff .isolated u k 5) = some (answer .isolated 2 k u) := by
 have g0 : diff .isolated u k 2 = (256*k + (688)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g1 : diff .isolated u k 3 = (128*k + (262)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g2 : diff .isolated u k 4 = (64*k + (225)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g3 : diff .isolated u k 5 = (64*k + (17)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 rw [g0,g1,g2,g3]
 unfold decode4 signature
 rw [show ((256*k + (688)):Int)%32 = 16 by omega]
 rw [show ((128*k + (262)):Int)%32 = 6 by omega]
 rw [show ((64*k + (225)):Int)%32 = 1 by omega]
 rw [show ((64*k + (17)):Int)%32 = 17 by omega]
 change some (answer .isolated 2 (((256*k + (688)) - (688)) / 256) 0) = _
 rw [show (((256*k + (688)) - (688)) / 256) = k by omega]
 rfl

theorem inv_isolated_3 (u k : Int) :
    decode4 (diff .isolated u k 3) (diff .isolated u k 4) (diff .isolated u k 5) (diff .isolated u k 6) = some (answer .isolated 3 k u) := by
 have g0 : diff .isolated u k 3 = (128*k + (262)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g1 : diff .isolated u k 4 = (64*k + (225)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g2 : diff .isolated u k 5 = (64*k + (17)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g3 : diff .isolated u k 6 = (256*k + (944)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 rw [g0,g1,g2,g3]
 unfold decode4 signature
 rw [show ((128*k + (262)):Int)%32 = 6 by omega]
 rw [show ((64*k + (225)):Int)%32 = 1 by omega]
 rw [show ((64*k + (17)):Int)%32 = 17 by omega]
 rw [show ((256*k + (944)):Int)%32 = 16 by omega]
 change some (answer .isolated 3 (((128*k + (262)) - (262)) / 128) 0) = _
 rw [show (((128*k + (262)) - (262)) / 128) = k by omega]
 rfl
end Earlier.Readout
