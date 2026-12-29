import Keys
namespace Earlier.Readout
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
theorem inv_earlierOdd_0 (u k : Int) :
    decode4 (diff .earlierOdd u k 0) (diff .earlierOdd u k 1) (diff .earlierOdd u k 2) (diff .earlierOdd u k 3) = some (answer .earlierOdd 0 k u) := by
 have g0 : diff .earlierOdd u k 0 = ((-32)*u + (108)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g1 : diff .earlierOdd u k 1 = ((44)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g2 : diff .earlierOdd u k 2 = (128*k + (32)*u + (-26)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g3 : diff .earlierOdd u k 3 = (64*k + (161)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 rw [g0,g1,g2,g3]
 unfold decode4 signature
 rw [show (((-32)*u + (108)):Int)%32 = 12 by omega]
 rw [show (((44)):Int)%32 = 12 by omega]
 rw [show ((128*k + (32)*u + (-26)):Int)%32 = 6 by omega]
 rw [show ((64*k + (161)):Int)%32 = 1 by omega]
 change some (answer .earlierOdd 0 (((64*k + (161)) - (161)) / 64) ((-(((-32)*u + (108)) - (108))) / 32)) = _
 rw [show ((-(((-32)*u + (108)) - (108))) / 32) = u by omega]
 rw [show (((64*k + (161)) - (161)) / 64) = k by omega]

theorem inv_earlierOdd_1 (u k : Int) :
    decode4 (diff .earlierOdd u k 1) (diff .earlierOdd u k 2) (diff .earlierOdd u k 3) (diff .earlierOdd u k 4) = some (answer .earlierOdd 1 k u) := by
 have g0 : diff .earlierOdd u k 1 = ((44)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g1 : diff .earlierOdd u k 2 = (128*k + (32)*u + (-26)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g2 : diff .earlierOdd u k 3 = (64*k + (161)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g3 : diff .earlierOdd u k 4 = (64*k + (-15)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 rw [g0,g1,g2,g3]
 unfold decode4 signature
 rw [show (((44)):Int)%32 = 12 by omega]
 rw [show ((128*k + (32)*u + (-26)):Int)%32 = 6 by omega]
 rw [show ((64*k + (161)):Int)%32 = 1 by omega]
 rw [show ((64*k + (-15)):Int)%32 = 17 by omega]
 change some (answer .earlierOdd 1 (((64*k + (161)) - (161)) / 64) (((128*k + (32)*u + (-26)) - (-26) - 128*(((64*k + (161)) - (161)) / 64)) / 32)) = _
 rw [show (((128*k + (32)*u + (-26)) - (-26) - 128*(((64*k + (161)) - (161)) / 64)) / 32) = u by omega]
 rw [show (((64*k + (161)) - (161)) / 64) = k by omega]

theorem inv_earlierOdd_2 (u k : Int) :
    decode4 (diff .earlierOdd u k 2) (diff .earlierOdd u k 3) (diff .earlierOdd u k 4) (diff .earlierOdd u k 5) = some (answer .earlierOdd 2 k u) := by
 have g0 : diff .earlierOdd u k 2 = (128*k + (32)*u + (-26)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g1 : diff .earlierOdd u k 3 = (64*k + (161)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g2 : diff .earlierOdd u k 4 = (64*k + (-15)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g3 : diff .earlierOdd u k 5 = (256*k + (712)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 rw [g0,g1,g2,g3]
 unfold decode4 signature
 rw [show ((128*k + (32)*u + (-26)):Int)%32 = 6 by omega]
 rw [show ((64*k + (161)):Int)%32 = 1 by omega]
 rw [show ((64*k + (-15)):Int)%32 = 17 by omega]
 rw [show ((256*k + (712)):Int)%32 = 8 by omega]
 change some (answer .earlierOdd 2 (((64*k + (161)) - (161)) / 64) (((128*k + (32)*u + (-26)) - (-26) - 128*(((64*k + (161)) - (161)) / 64)) / 32)) = _
 rw [show (((128*k + (32)*u + (-26)) - (-26) - 128*(((64*k + (161)) - (161)) / 64)) / 32) = u by omega]
 rw [show (((64*k + (161)) - (161)) / 64) = k by omega]

theorem inv_earlierOdd_3 (u k : Int) :
    decode4 (diff .earlierOdd u k 3) (diff .earlierOdd u k 4) (diff .earlierOdd u k 5) (diff .earlierOdd u k 6) = some (answer .earlierOdd 3 k u) := by
 have g0 : diff .earlierOdd u k 3 = (64*k + (161)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g1 : diff .earlierOdd u k 4 = (64*k + (-15)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g2 : diff .earlierOdd u k 5 = (256*k + (712)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g3 : diff .earlierOdd u k 6 = ((-32)*u + (108)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 rw [g0,g1,g2,g3]
 unfold decode4 signature
 rw [show ((64*k + (161)):Int)%32 = 1 by omega]
 rw [show ((64*k + (-15)):Int)%32 = 17 by omega]
 rw [show ((256*k + (712)):Int)%32 = 8 by omega]
 rw [show (((-32)*u + (108)):Int)%32 = 12 by omega]
 change some (answer .earlierOdd 3 (((64*k + (161)) - (161)) / 64) ((-(((-32)*u + (108)) - (108))) / 32)) = _
 rw [show ((-(((-32)*u + (108)) - (108))) / 32) = u by omega]
 rw [show (((64*k + (161)) - (161)) / 64) = k by omega]

theorem inv_earlierOdd_4 (u k : Int) :
    decode4 (diff .earlierOdd u k 4) (diff .earlierOdd u k 5) (diff .earlierOdd u k 6) (diff .earlierOdd u k 7) = some (answer .earlierOdd 4 k u) := by
 have g0 : diff .earlierOdd u k 4 = (64*k + (-15)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g1 : diff .earlierOdd u k 5 = (256*k + (712)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g2 : diff .earlierOdd u k 6 = ((-32)*u + (108)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g3 : diff .earlierOdd u k 7 = ((44)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 rw [g0,g1,g2,g3]
 unfold decode4 signature
 rw [show ((64*k + (-15)):Int)%32 = 17 by omega]
 rw [show ((256*k + (712)):Int)%32 = 8 by omega]
 rw [show (((-32)*u + (108)):Int)%32 = 12 by omega]
 rw [show (((44)):Int)%32 = 12 by omega]
 change some (answer .earlierOdd 4 (((64*k + (-15)) - (-15)) / 64) ((-(((-32)*u + (108)) - (108))) / 32)) = _
 rw [show ((-(((-32)*u + (108)) - (108))) / 32) = u by omega]
 rw [show (((64*k + (-15)) - (-15)) / 64) = k by omega]

theorem inv_earlierOdd_5 (u k : Int) :
    decode4 (diff .earlierOdd u k 5) (diff .earlierOdd u k 6) (diff .earlierOdd u k 7) (diff .earlierOdd u k 8) = some (answer .earlierOdd 5 k u) := by
 have g0 : diff .earlierOdd u k 5 = (256*k + (712)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g1 : diff .earlierOdd u k 6 = ((-32)*u + (108)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g2 : diff .earlierOdd u k 7 = ((44)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g3 : diff .earlierOdd u k 8 = (128*k + (32)*u + (102)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 rw [g0,g1,g2,g3]
 unfold decode4 signature
 rw [show ((256*k + (712)):Int)%32 = 8 by omega]
 rw [show (((-32)*u + (108)):Int)%32 = 12 by omega]
 rw [show (((44)):Int)%32 = 12 by omega]
 rw [show ((128*k + (32)*u + (102)):Int)%32 = 6 by omega]
 change some (answer .earlierOdd 5 (((256*k + (712)) - (712)) / 256) ((-(((-32)*u + (108)) - (108))) / 32)) = _
 rw [show ((-(((-32)*u + (108)) - (108))) / 32) = u by omega]
 rw [show (((256*k + (712)) - (712)) / 256) = k by omega]
end Earlier.Readout
