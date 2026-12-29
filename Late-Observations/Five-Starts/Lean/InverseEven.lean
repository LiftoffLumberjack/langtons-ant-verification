import Keys
namespace Earlier.Readout
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
theorem inv_even_0 (u k : Int) :
    decode4 (diff .even u k 0) (diff .even u k 1) (diff .even u k 2) (diff .even u k 3) = some (answer .even 0 k u) := by
 have g0 : diff .even u k 0 = (128*k + (134)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g1 : diff .even u k 1 = (64*k + (161)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g2 : diff .even u k 2 = (64*k + (-32)*u + (-111)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g3 : diff .even u k 3 = ((44)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 rw [g0,g1,g2,g3]
 unfold decode4 signature
 rw [show ((128*k + (134)):Int)%32 = 6 by omega]
 rw [show ((64*k + (161)):Int)%32 = 1 by omega]
 rw [show ((64*k + (-32)*u + (-111)):Int)%32 = 17 by omega]
 rw [show (((44)):Int)%32 = 12 by omega]
 change some (answer .even 0 (((128*k + (134)) - (134)) / 128) ((-((64*k + (-32)*u + (-111)) - (-111) - 64*(((128*k + (134)) - (134)) / 128))) / 32)) = _
 rw [show ((-((64*k + (-32)*u + (-111)) - (-111) - 64*(((128*k + (134)) - (134)) / 128))) / 32) = u by omega]
 rw [show (((128*k + (134)) - (134)) / 128) = k by omega]

theorem inv_even_1 (u k : Int) :
    decode4 (diff .even u k 1) (diff .even u k 2) (diff .even u k 3) (diff .even u k 4) = some (answer .even 1 k u) := by
 have g0 : diff .even u k 1 = (64*k + (161)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g1 : diff .even u k 2 = (64*k + (-32)*u + (-111)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g2 : diff .even u k 3 = ((44)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g3 : diff .even u k 4 = ((32)*u + (44)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 rw [g0,g1,g2,g3]
 unfold decode4 signature
 rw [show ((64*k + (161)):Int)%32 = 1 by omega]
 rw [show ((64*k + (-32)*u + (-111)):Int)%32 = 17 by omega]
 rw [show (((44)):Int)%32 = 12 by omega]
 rw [show (((32)*u + (44)):Int)%32 = 12 by omega]
 change some (answer .even 1 (((64*k + (161)) - (161)) / 64) ((-((64*k + (-32)*u + (-111)) - (-111) - 64*(((64*k + (161)) - (161)) / 64))) / 32)) = _
 rw [show ((-((64*k + (-32)*u + (-111)) - (-111) - 64*(((64*k + (161)) - (161)) / 64))) / 32) = u by omega]
 rw [show (((64*k + (161)) - (161)) / 64) = k by omega]

theorem inv_even_2 (u k : Int) :
    decode4 (diff .even u k 2) (diff .even u k 3) (diff .even u k 4) (diff .even u k 5) = some (answer .even 2 k u) := by
 have g0 : diff .even u k 2 = (64*k + (-32)*u + (-111)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g1 : diff .even u k 3 = ((44)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g2 : diff .even u k 4 = ((32)*u + (44)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g3 : diff .even u k 5 = (256*k + (712)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 rw [g0,g1,g2,g3]
 unfold decode4 signature
 rw [show ((64*k + (-32)*u + (-111)):Int)%32 = 17 by omega]
 rw [show (((44)):Int)%32 = 12 by omega]
 rw [show (((32)*u + (44)):Int)%32 = 12 by omega]
 rw [show ((256*k + (712)):Int)%32 = 8 by omega]
 change some (answer .even 2 (((256*k + (712)) - (712)) / 256) ((-((64*k + (-32)*u + (-111)) - (-111) - 64*(((256*k + (712)) - (712)) / 256))) / 32)) = _
 rw [show ((-((64*k + (-32)*u + (-111)) - (-111) - 64*(((256*k + (712)) - (712)) / 256))) / 32) = u by omega]
 rw [show (((256*k + (712)) - (712)) / 256) = k by omega]

theorem inv_even_3 (u k : Int) :
    decode4 (diff .even u k 3) (diff .even u k 4) (diff .even u k 5) (diff .even u k 6) = some (answer .even 3 k u) := by
 have g0 : diff .even u k 3 = ((44)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g1 : diff .even u k 4 = ((32)*u + (44)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g2 : diff .even u k 5 = (256*k + (712)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g3 : diff .even u k 6 = (128*k + (262)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 rw [g0,g1,g2,g3]
 unfold decode4 signature
 rw [show (((44)):Int)%32 = 12 by omega]
 rw [show (((32)*u + (44)):Int)%32 = 12 by omega]
 rw [show ((256*k + (712)):Int)%32 = 8 by omega]
 rw [show ((128*k + (262)):Int)%32 = 6 by omega]
 change some (answer .even 3 (((256*k + (712)) - (712)) / 256) ((((32)*u + (44)) - (44)) / 32)) = _
 rw [show ((((32)*u + (44)) - (44)) / 32) = u by omega]
 rw [show (((256*k + (712)) - (712)) / 256) = k by omega]

theorem inv_even_4 (u k : Int) :
    decode4 (diff .even u k 4) (diff .even u k 5) (diff .even u k 6) (diff .even u k 7) = some (answer .even 4 k u) := by
 have g0 : diff .even u k 4 = ((32)*u + (44)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g1 : diff .even u k 5 = (256*k + (712)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g2 : diff .even u k 6 = (128*k + (262)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g3 : diff .even u k 7 = (64*k + (225)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 rw [g0,g1,g2,g3]
 unfold decode4 signature
 rw [show (((32)*u + (44)):Int)%32 = 12 by omega]
 rw [show ((256*k + (712)):Int)%32 = 8 by omega]
 rw [show ((128*k + (262)):Int)%32 = 6 by omega]
 rw [show ((64*k + (225)):Int)%32 = 1 by omega]
 change some (answer .even 4 (((256*k + (712)) - (712)) / 256) ((((32)*u + (44)) - (44)) / 32)) = _
 rw [show ((((32)*u + (44)) - (44)) / 32) = u by omega]
 rw [show (((256*k + (712)) - (712)) / 256) = k by omega]

theorem inv_even_5 (u k : Int) :
    decode4 (diff .even u k 5) (diff .even u k 6) (diff .even u k 7) (diff .even u k 8) = some (answer .even 5 k u) := by
 have g0 : diff .even u k 5 = (256*k + (712)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g1 : diff .even u k 6 = (128*k + (262)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g2 : diff .even u k 7 = (64*k + (225)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 have g3 : diff .even u k 8 = (64*k + (-32)*u + (-47)) := by
   simp [diff,eventPlus,width,eventAt,phase4,Six.nth,evenBatch,oddBatch,sorted,endRows,beginRows,
         Mark.value,Ant.Mark.time,Int.mul_add,Int.add_mul]
   <;> omega
 rw [g0,g1,g2,g3]
 unfold decode4 signature
 rw [show ((256*k + (712)):Int)%32 = 8 by omega]
 rw [show ((128*k + (262)):Int)%32 = 6 by omega]
 rw [show ((64*k + (225)):Int)%32 = 1 by omega]
 rw [show ((64*k + (-32)*u + (-47)):Int)%32 = 17 by omega]
 change some (answer .even 5 (((256*k + (712)) - (712)) / 256) ((-((64*k + (-32)*u + (-47)) - (-47) - 64*(((256*k + (712)) - (712)) / 256))) / 32)) = _
 rw [show ((-((64*k + (-32)*u + (-47)) - (-47) - 64*(((256*k + (712)) - (712)) / 256))) / 32) = u by omega]
 rw [show (((256*k + (712)) - (712)) / 256) = k by omega]
end Earlier.Readout
