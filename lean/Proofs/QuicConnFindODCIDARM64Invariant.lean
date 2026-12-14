import Proofs.QuicConnFindODCIDARM64Finish
import Proofs.QuicConnFindODCIDARM64Capacity
import Proofs.QuicConnFindODCIDWords

namespace Quic.ConnFindODCID.ARM64

open Arm64 Quic.Put24.Contract Registered

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

variable {base target : Word} {m : Memory} {s : State} {b : Buffers} {i n : Nat}

theorem extendZero (v : BitVec 32) : v.setWidth 64 = 0#64 ↔ v = 0#32 := by
  constructor
  · intro h
    simpa using congrArg (BitVec.setWidth 32) h
  · rintro rfl; rfl

def classify (m : Memory) (b : Buffers) (a : Word) : Check :=
  if m.read32 (a + 4) = 0 then .unused
  else if m.read64 (a + 16) = 0 then .client
  else if m.read64 (a + 8) ≠ 1 then .state
  else if m.read64 (a + 32) ≠ m.read64 b.socket then .socket
  else if m.read64 (a + 232) ≠ m.read64 b.cid then .length
  else if m.read64 (b.cid + 8) ≠ m.read64 (a + 240) then .id0
  else if m.read64 (b.cid + 16) ≠ m.read64 (a + 248) then .id1
  else if m.read64 (b.cid + 24) ≠ m.read64 (a + 256) then .id2
  else if m.read64 b.address ≠ m.read64 (a + 40) then .address0
  else if m.read64 (b.address + 8) ≠ m.read64 (a + 48) then .address1
  else if m.read64 (b.address + 16) ≠ m.read64 (a + 56) then .address2
  else if m.read64 (b.address + 24) ≠ m.read64 (a + 64) then .address3
  else .hit

theorem classify_eq (m : Memory) (b : Buffers) (a : Word) :
    check (reader.query m b) (reader.slot m a) = classify m b a := by
  rw [checkWords]
  simp only [compareWords,wordRead,dwordRead,classify]

structure Preserves (initial : State) (b : Buffers) (s : State) : Prop where
  mem : s.mem = initial.mem
  stack : s.sp = initial.sp
  ambientEq : ambient s = ambient initial
  link : s.readReg64 (g 30) = initial.readReg64 (g 30)
  out : s.readReg64 (g 5) = b.output
  preserved : ∀ j : BitVec 5, 18 ≤ j.toNat → s.regs.read j = initial.regs.read j

structure Invariant (initial : State) (b : Buffers) (i n : Nat) (s : State) : Prop
    extends Preserves initial b s where
  cid : s.readReg64 (g 0) = b.cid
  sock : s.readReg64 (g 1) = initial.mem.read64 b.socket
  address : s.readReg64 (g 2) = b.address
  node : s.readReg64 (g 3) = b.node
  size : s.readReg64 (g 10) = initial.mem.read64 b.cid
  count : s.readReg64 (g 11) = BitVec.ofNat 64 n
  slot : s.readReg64 (g 12) = slotAddress b ConnAt.tableOffset i

structure Access (m : Memory) (b : Buffers) (i : Nat) : Prop where
  slot : ∀ off len, off + len ≤ 2520 →
    m.canRead (slotAddress b ConnAt.tableOffset i + BitVec.ofNat 64 off) len = true
  cid : ∀ off, off + 8 ≤ 32 → m.canRead (b.cid + BitVec.ofNat 64 off) 8 = true
  address : ∀ off, off + 8 ≤ 32 → m.canRead (b.address + BitVec.ofNat 64 off) 8 = true

theorem accessAt {os : OS} {l : Load os.profile} {u : Invocation} (e : Entry os l u)
    (room : 32 ≤ reader.capacity u.cpu.mem (buffers u.cpu))
    (hit : i < reader.count u.cpu.mem (buffers u.cpu)) :
    Access u.cpu.mem (buffers u.cpu) i := by
  let b := buffers u.cpu
  constructor
  · intro off len bound
    rw [slotAdd]
    exact e.readable ⟨b.node,u.extents.node⟩ (by simp [Buffers.inputRegions,b]) _ _
      (slotFits _ _ _ _ e.layout _ _ _ hit bound)
  · intro off bound
    exact e.readable ⟨b.cid,u.extents.cid⟩ (by simp [Buffers.inputRegions,b]) _ _
      (Nat.le_trans bound (Nat.le_trans room e.layout.capacity))
  · intro off bound
    exact e.readable ⟨b.address,32⟩ (by simp [Buffers.inputRegions,b]) _ _ bound

variable {u : State}

theorem Invariant.setPC (h : Invariant u b i n s) (pc : Word) :
    Invariant u b i n (s.setPC pc) :=
  ⟨⟨h.mem,h.stack,h.ambientEq,h.link,h.out,h.preserved⟩,h.cid,h.sock,h.address,h.node,
    h.size,h.count,h.slot⟩

theorem Invariant.compare (h : Invariant u b i n s) (x y : Word) :
    Invariant u b i n (s.setPState (cmpFlags x y)).advancePC :=
  ⟨⟨h.mem,h.stack,h.ambientEq,h.link,h.out,h.preserved⟩,h.cid,h.sock,h.address,h.node,
    h.size,h.count,h.slot⟩

theorem Invariant.scratch9 (h : Invariant u b i n s) (v : Word) :
    Invariant u b i n (rwrite s 9 v) := by
  refine ⟨⟨h.mem,h.stack,h.ambientEq,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [g,State.readReg64,State.readReg,State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write,rwrite] using h.link
  · simpa [g,State.readReg64,State.readReg,State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write,rwrite] using h.out
  · intro j high
    have away : j ≠ 9#5 := by intro eq; subst j; revert high; decide
    simpa [rwrite,State.advancePC,State.writeReg64,State.writeReg,g,RegFile.read,RegFile.write,away]
      using h.preserved j high
  · simpa [g,State.readReg64,State.readReg,State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write,rwrite] using h.cid
  · simpa [g,State.readReg64,State.readReg,State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write,rwrite] using h.sock
  · simpa [g,State.readReg64,State.readReg,State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write,rwrite] using h.address
  · simpa [g,State.readReg64,State.readReg,State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write,rwrite] using h.node
  · simpa [g,State.readReg64,State.readReg,State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write,rwrite] using h.size
  · simpa [g,State.readReg64,State.readReg,State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write,rwrite] using h.count
  · simpa [g,State.readReg64,State.readReg,State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write,rwrite] using h.slot

theorem Invariant.scratch13 (h : Invariant u b i n s) (v : Word) :
    Invariant u b i n (rwrite s 13 v) := by
  refine ⟨⟨h.mem,h.stack,h.ambientEq,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [g,State.readReg64,State.readReg,State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write,rwrite] using h.link
  · simpa [g,State.readReg64,State.readReg,State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write,rwrite] using h.out
  · intro j high
    have away : j ≠ 13#5 := by intro eq; subst j; revert high; decide
    simpa [rwrite,State.advancePC,State.writeReg64,State.writeReg,g,RegFile.read,RegFile.write,away]
      using h.preserved j high
  · simpa [g,State.readReg64,State.readReg,State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write,rwrite] using h.cid
  · simpa [g,State.readReg64,State.readReg,State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write,rwrite] using h.sock
  · simpa [g,State.readReg64,State.readReg,State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write,rwrite] using h.address
  · simpa [g,State.readReg64,State.readReg,State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write,rwrite] using h.node
  · simpa [g,State.readReg64,State.readReg,State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write,rwrite] using h.size
  · simpa [g,State.readReg64,State.readReg,State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write,rwrite] using h.count
  · simpa [g,State.readReg64,State.readReg,State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write,rwrite] using h.slot


end Quic.ConnFindODCID.ARM64
