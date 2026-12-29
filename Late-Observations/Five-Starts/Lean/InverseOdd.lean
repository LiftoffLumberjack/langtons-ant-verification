import Keys
namespace Earlier.Readout
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
theorem inv_odd_0 (u k : Int) :
    decode4 (diff .odd u k 0) (diff .odd u k 1) (diff .odd u k 2) (diff .odd u k 3) = some (answer .odd 0 k u) := by
 have g0 : diff .odd u k 0 = ((44)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g1 : diff .odd u k 1 = ((32)*u + (152)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g2 : diff .odd u k 2 = (128*k + (134)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g3 : diff .odd u k 3 = (64*k + (161)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 rw [g0,g1,g2,g3]
 unfold decode4 signature
 rw [show (((44)):Int)%32 = 12 by omega]
 rw [show (((32)*u + (152)):Int)%32 = 24 by omega]
 rw [show ((128*k + (134)):Int)%32 = 6 by omega]
 rw [show ((64*k + (161)):Int)%32 = 1 by omega]
 change some (answer .odd 0 (((128*k + (134)) - (134)) / 128) ((((32)*u + (152)) - (152)) / 32)) = _
 rw [show ((((32)*u + (152)) - (152)) / 32) = u by omega]
 rw [show (((128*k + (134)) - (134)) / 128) = k by omega]

theorem inv_odd_1 (u k : Int) :
    decode4 (diff .odd u k 1) (diff .odd u k 2) (diff .odd u k 3) (diff .odd u k 4) = some (answer .odd 1 k u) := by
 have g0 : diff .odd u k 1 = ((32)*u + (152)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g1 : diff .odd u k 2 = (128*k + (134)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g2 : diff .odd u k 3 = (64*k + (161)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g3 : diff .odd u k 4 = (64*k + (41)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 rw [g0,g1,g2,g3]
 unfold decode4 signature
 rw [show (((32)*u + (152)):Int)%32 = 24 by omega]
 rw [show ((128*k + (134)):Int)%32 = 6 by omega]
 rw [show ((64*k + (161)):Int)%32 = 1 by omega]
 rw [show ((64*k + (41)):Int)%32 = 9 by omega]
 change some (answer .odd 1 (((128*k + (134)) - (134)) / 128) ((((32)*u + (152)) - (152)) / 32)) = _
 rw [show ((((32)*u + (152)) - (152)) / 32) = u by omega]
 rw [show (((128*k + (134)) - (134)) / 128) = k by omega]

theorem inv_odd_2 (u k : Int) :
    decode4 (diff .odd u k 2) (diff .odd u k 3) (diff .odd u k 4) (diff .odd u k 5) = some (answer .odd 2 k u) := by
 have g0 : diff .odd u k 2 = (128*k + (134)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g1 : diff .odd u k 3 = (64*k + (161)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g2 : diff .odd u k 4 = (64*k + (41)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g3 : diff .odd u k 5 = (256*k + (-32)*u + (452)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 rw [g0,g1,g2,g3]
 unfold decode4 signature
 rw [show ((128*k + (134)):Int)%32 = 6 by omega]
 rw [show ((64*k + (161)):Int)%32 = 1 by omega]
 rw [show ((64*k + (41)):Int)%32 = 9 by omega]
 rw [show ((256*k + (-32)*u + (452)):Int)%32 = 4 by omega]
 change some (answer .odd 2 (((128*k + (134)) - (134)) / 128) ((-((256*k + (-32)*u + (452)) - (452) - 256*(((128*k + (134)) - (134)) / 128))) / 32)) = _
 rw [show ((-((256*k + (-32)*u + (452)) - (452) - 256*(((128*k + (134)) - (134)) / 128))) / 32) = u by omega]
 rw [show (((128*k + (134)) - (134)) / 128) = k by omega]

theorem inv_odd_3 (u k : Int) :
    decode4 (diff .odd u k 3) (diff .odd u k 4) (diff .odd u k 5) (diff .odd u k 6) = some (answer .odd 3 k u) := by
 have g0 : diff .odd u k 3 = (64*k + (161)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g1 : diff .odd u k 4 = (64*k + (41)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g2 : diff .odd u k 5 = (256*k + (-32)*u + (452)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g3 : diff .odd u k 6 = ((44)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 rw [g0,g1,g2,g3]
 unfold decode4 signature
 rw [show ((64*k + (161)):Int)%32 = 1 by omega]
 rw [show ((64*k + (41)):Int)%32 = 9 by omega]
 rw [show ((256*k + (-32)*u + (452)):Int)%32 = 4 by omega]
 rw [show (((44)):Int)%32 = 12 by omega]
 change some (answer .odd 3 (((64*k + (161)) - (161)) / 64) ((-((256*k + (-32)*u + (452)) - (452) - 256*(((64*k + (161)) - (161)) / 64))) / 32)) = _
 rw [show ((-((256*k + (-32)*u + (452)) - (452) - 256*(((64*k + (161)) - (161)) / 64))) / 32) = u by omega]
 rw [show (((64*k + (161)) - (161)) / 64) = k by omega]

theorem inv_odd_4 (u k : Int) :
    decode4 (diff .odd u k 4) (diff .odd u k 5) (diff .odd u k 6) (diff .odd u k 7) = some (answer .odd 4 k u) := by
 have g0 : diff .odd u k 4 = (64*k + (41)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g1 : diff .odd u k 5 = (256*k + (-32)*u + (452)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g2 : diff .odd u k 6 = ((44)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g3 : diff .odd u k 7 = ((32)*u + (152)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 rw [g0,g1,g2,g3]
 unfold decode4 signature
 rw [show ((64*k + (41)):Int)%32 = 9 by omega]
 rw [show ((256*k + (-32)*u + (452)):Int)%32 = 4 by omega]
 rw [show (((44)):Int)%32 = 12 by omega]
 rw [show (((32)*u + (152)):Int)%32 = 24 by omega]
 change some (answer .odd 4 (((64*k + (41)) - (41)) / 64) ((-((256*k + (-32)*u + (452)) - (452) - 256*(((64*k + (41)) - (41)) / 64))) / 32)) = _
 rw [show ((-((256*k + (-32)*u + (452)) - (452) - 256*(((64*k + (41)) - (41)) / 64))) / 32) = u by omega]
 rw [show (((64*k + (41)) - (41)) / 64) = k by omega]

theorem inv_odd_5 (u k : Int) :
    decode4 (diff .odd u k 5) (diff .odd u k 6) (diff .odd u k 7) (diff .odd u k 8) = some (answer .odd 5 k u) := by
 have g0 : diff .odd u k 5 = (256*k + (-32)*u + (452)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g1 : diff .odd u k 6 = ((44)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g2 : diff .odd u k 7 = ((32)*u + (152)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g3 : diff .odd u k 8 = (128*k + (262)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 rw [g0,g1,g2,g3]
 unfold decode4 signature
 rw [show ((256*k + (-32)*u + (452)):Int)%32 = 4 by omega]
 rw [show (((44)):Int)%32 = 12 by omega]
 rw [show (((32)*u + (152)):Int)%32 = 24 by omega]
 rw [show ((128*k + (262)):Int)%32 = 6 by omega]
 change some (answer .odd 5 (((128*k + (262)) - (262)) / 128) ((-((256*k + (-32)*u + (452)) - (452) - 256*(((128*k + (262)) - (262)) / 128))) / 32)) = _
 rw [show ((-((256*k + (-32)*u + (452)) - (452) - 256*(((128*k + (262)) - (262)) / 128))) / 32) = u by omega]
 rw [show (((128*k + (262)) - (262)) / 128) = k by omega]
end Earlier.Readout
