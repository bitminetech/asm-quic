namespace Quic.StreamTell.Registered

theorem flagBit0 (z : BitVec 64) : z.getLsbD 0 = (! decide (z &&& 1 = 0)) := by
  rw [show (1 : BitVec 64) = BitVec.twoPow 64 0 from rfl,BitVec.and_twoPow]
  cases z.getLsbD 0 <;> decide

theorem flagBit6 (z : BitVec 64) : z.getLsbD 6 = (! decide (z &&& 64 = 0)) := by
  rw [show (64 : BitVec 64) = BitVec.twoPow 64 6 from rfl,BitVec.and_twoPow]
  cases z.getLsbD 6 <;> decide

theorem flagBit8 (z : BitVec 64) : z.getLsbD 8 = (! decide (z &&& 256 = 0)) := by
  rw [show (256 : BitVec 64) = BitVec.twoPow 64 8 from rfl,BitVec.and_twoPow]
  cases z.getLsbD 8 <;> decide

end Quic.StreamTell.Registered
