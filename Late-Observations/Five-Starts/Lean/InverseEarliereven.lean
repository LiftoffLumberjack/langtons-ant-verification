import Keys
namespace Earlier.Readout
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
theorem inv_earlierEven_0 (u k : Int) :
    decode4 (diff .earlierEven u k 0) (diff .earlierEven u k 1) (diff .earlierEven u k 2) (diff .earlierEven u k 3) = some (answer .earlierEven 0 k u) := by
 have g0 : diff .earlierEven u k 0 = (128*k + (190)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g1 : diff .earlierEven u k 1 = (64*k + (161)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g2 : diff .earlierEven u k 2 = (64*k + (-15)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g3 : diff .earlierEven u k 3 = ((-32)*u + (216)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 rw [g0,g1,g2,g3]
 unfold decode4 signature
 rw [show ((128*k + (190)):Int)%32 = 30 by omega]
 rw [show ((64*k + (161)):Int)%32 = 1 by omega]
 rw [show ((64*k + (-15)):Int)%32 = 17 by omega]
 rw [show (((-32)*u + (216)):Int)%32 = 24 by omega]
 change some (answer .earlierEven 0 (((128*k + (190)) - (190)) / 128) ((-(((-32)*u + (216)) - (216))) / 32)) = _
 rw [show ((-(((-32)*u + (216)) - (216))) / 32) = u by omega]
 rw [show (((128*k + (190)) - (190)) / 128) = k by omega]

theorem inv_earlierEven_1 (u k : Int) :
    decode4 (diff .earlierEven u k 1) (diff .earlierEven u k 2) (diff .earlierEven u k 3) (diff .earlierEven u k 4) = some (answer .earlierEven 1 k u) := by
 have g0 : diff .earlierEven u k 1 = (64*k + (161)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g1 : diff .earlierEven u k 2 = (64*k + (-15)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g2 : diff .earlierEven u k 3 = ((-32)*u + (216)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g3 : diff .earlierEven u k 4 = ((44)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 rw [g0,g1,g2,g3]
 unfold decode4 signature
 rw [show ((64*k + (161)):Int)%32 = 1 by omega]
 rw [show ((64*k + (-15)):Int)%32 = 17 by omega]
 rw [show (((-32)*u + (216)):Int)%32 = 24 by omega]
 rw [show (((44)):Int)%32 = 12 by omega]
 change some (answer .earlierEven 1 (((64*k + (161)) - (161)) / 64) ((-(((-32)*u + (216)) - (216))) / 32)) = _
 rw [show ((-(((-32)*u + (216)) - (216))) / 32) = u by omega]
 rw [show (((64*k + (161)) - (161)) / 64) = k by omega]

theorem inv_earlierEven_2 (u k : Int) :
    decode4 (diff .earlierEven u k 2) (diff .earlierEven u k 3) (diff .earlierEven u k 4) (diff .earlierEven u k 5) = some (answer .earlierEven 2 k u) := by
 have g0 : diff .earlierEven u k 2 = (64*k + (-15)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g1 : diff .earlierEven u k 3 = ((-32)*u + (216)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g2 : diff .earlierEven u k 4 = ((44)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g3 : diff .earlierEven u k 5 = (256*k + (32)*u + (388)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 rw [g0,g1,g2,g3]
 unfold decode4 signature
 rw [show ((64*k + (-15)):Int)%32 = 17 by omega]
 rw [show (((-32)*u + (216)):Int)%32 = 24 by omega]
 rw [show (((44)):Int)%32 = 12 by omega]
 rw [show ((256*k + (32)*u + (388)):Int)%32 = 4 by omega]
 change some (answer .earlierEven 2 (((64*k + (-15)) - (-15)) / 64) ((-(((-32)*u + (216)) - (216))) / 32)) = _
 rw [show ((-(((-32)*u + (216)) - (216))) / 32) = u by omega]
 rw [show (((64*k + (-15)) - (-15)) / 64) = k by omega]

theorem inv_earlierEven_3 (u k : Int) :
    decode4 (diff .earlierEven u k 3) (diff .earlierEven u k 4) (diff .earlierEven u k 5) (diff .earlierEven u k 6) = some (answer .earlierEven 3 k u) := by
 have g0 : diff .earlierEven u k 3 = ((-32)*u + (216)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g1 : diff .earlierEven u k 4 = ((44)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g2 : diff .earlierEven u k 5 = (256*k + (32)*u + (388)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g3 : diff .earlierEven u k 6 = (128*k + (318)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 rw [g0,g1,g2,g3]
 unfold decode4 signature
 rw [show (((-32)*u + (216)):Int)%32 = 24 by omega]
 rw [show (((44)):Int)%32 = 12 by omega]
 rw [show ((256*k + (32)*u + (388)):Int)%32 = 4 by omega]
 rw [show ((128*k + (318)):Int)%32 = 30 by omega]
 change some (answer .earlierEven 3 (((128*k + (318)) - (318)) / 128) ((-(((-32)*u + (216)) - (216))) / 32)) = _
 rw [show ((-(((-32)*u + (216)) - (216))) / 32) = u by omega]
 rw [show (((128*k + (318)) - (318)) / 128) = k by omega]

theorem inv_earlierEven_4 (u k : Int) :
    decode4 (diff .earlierEven u k 4) (diff .earlierEven u k 5) (diff .earlierEven u k 6) (diff .earlierEven u k 7) = some (answer .earlierEven 4 k u) := by
 have g0 : diff .earlierEven u k 4 = ((44)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g1 : diff .earlierEven u k 5 = (256*k + (32)*u + (388)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g2 : diff .earlierEven u k 6 = (128*k + (318)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g3 : diff .earlierEven u k 7 = (64*k + (225)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 rw [g0,g1,g2,g3]
 unfold decode4 signature
 rw [show (((44)):Int)%32 = 12 by omega]
 rw [show ((256*k + (32)*u + (388)):Int)%32 = 4 by omega]
 rw [show ((128*k + (318)):Int)%32 = 30 by omega]
 rw [show ((64*k + (225)):Int)%32 = 1 by omega]
 change some (answer .earlierEven 4 (((128*k + (318)) - (318)) / 128) (((256*k + (32)*u + (388)) - (388) - 256*(((128*k + (318)) - (318)) / 128)) / 32)) = _
 rw [show (((256*k + (32)*u + (388)) - (388) - 256*(((128*k + (318)) - (318)) / 128)) / 32) = u by omega]
 rw [show (((128*k + (318)) - (318)) / 128) = k by omega]

theorem inv_earlierEven_5 (u k : Int) :
    decode4 (diff .earlierEven u k 5) (diff .earlierEven u k 6) (diff .earlierEven u k 7) (diff .earlierEven u k 8) = some (answer .earlierEven 5 k u) := by
 have g0 : diff .earlierEven u k 5 = (256*k + (32)*u + (388)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g1 : diff .earlierEven u k 6 = (128*k + (318)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g2 : diff .earlierEven u k 7 = (64*k + (225)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g3 : diff .earlierEven u k 8 = (64*k + (49)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 rw [g0,g1,g2,g3]
 unfold decode4 signature
 rw [show ((256*k + (32)*u + (388)):Int)%32 = 4 by omega]
 rw [show ((128*k + (318)):Int)%32 = 30 by omega]
 rw [show ((64*k + (225)):Int)%32 = 1 by omega]
 rw [show ((64*k + (49)):Int)%32 = 17 by omega]
 change some (answer .earlierEven 5 (((128*k + (318)) - (318)) / 128) (((256*k + (32)*u + (388)) - (388) - 256*(((128*k + (318)) - (318)) / 128)) / 32)) = _
 rw [show (((256*k + (32)*u + (388)) - (388) - 256*(((128*k + (318)) - (318)) / 128)) / 32) = u by omega]
 rw [show (((128*k + (318)) - (318)) / 128) = k by omega]
end Earlier.Readout
