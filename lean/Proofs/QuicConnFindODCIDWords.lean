import Proofs.QuicConnFindODCIDScan

namespace Quic.ConnFindODCID.Registered

open EthLib.Base.ByteOrder

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

def compareWords (r : Read memory) (m : memory) (b : Buffers) (a : Word) : Check :=
  if BitVec.ofNat 32 (r.number m (a + 4) 4) = 0 then .unused
  else if r.word m (a + 16) = 0 then .client
  else if r.word m (a + 8) ≠ 1 then .state
  else if r.word m (a + 32) ≠ r.word m b.socket then .socket
  else if r.word m (a + 232) ≠ r.word m b.cid then .length
  else if r.word m (b.cid + 8) ≠ r.word m (a + 240) then .id0
  else if r.word m (b.cid + 16) ≠ r.word m (a + 248) then .id1
  else if r.word m (b.cid + 24) ≠ r.word m (a + 256) then .id2
  else if r.word m b.address ≠ r.word m (a + 40) then .address0
  else if r.word m (b.address + 8) ≠ r.word m (a + 48) then .address1
  else if r.word m (b.address + 16) ≠ r.word m (a + 56) then .address2
  else if r.word m (b.address + 24) ≠ r.word m (a + 64) then .address3
  else .hit

theorem wordsEqual (r : Read memory) (m : memory) (a b : Word) :
    (r.bytes m a 8 = r.bytes m b 8) ↔ r.word m a = r.word m b :=
  wordBytes.symm

theorem checkWords (r : Read memory) (m : memory) (b : Buffers) (a : Word) :
    check (r.query m b) (r.slot m a) = compareWords r m b a := by
  simp only [check,Read.query,Read.slot,Read.cid,chunkRead,ne_eq,wordsEqual,compareWords]
  simp [BitVec.add_assoc,eq_comm]

theorem nextSlot (b : Buffers) (i : Nat) :
    slotAddress b ConnAt.tableOffset i + 2520 = slotAddress b ConnAt.tableOffset (i+1) := by
  simp [slotAddress,ConnAt.slotOffset,Nat.succ_mul,ConnAt.stride,BitVec.ofNat_add,BitVec.add_assoc]

theorem offsetFromBase (b : Buffers) (i : Nat) :
    slotAddress b ConnAt.tableOffset i - b.node =
      BitVec.ofNat 64 (ConnAt.slotOffset ConnAt.tableOffset i) := by
  rw [slotAddress,BitVec.add_comm,BitVec.add_sub_cancel]

end Quic.ConnFindODCID.Registered
