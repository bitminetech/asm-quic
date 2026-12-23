import Proofs.QuicUnprotectARM64Setup

namespace Quic.Unprotect.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


open Crypto.Baseline (BorrowScope)
variable {scope : BorrowScope}


open Quic.InstallKeys.ARM64 (wordRead)

attribute [local irreducible] Memory.read64 Memory.write64

theorem wordOther (m : Memory) (v : Address) {addr : Address} (room : addr.toNat+8 ≤ 2^64)
    (a : Address) (off : ¬within addr 8 a) :
    (m.write64 addr v).cells a = m.cells a := by
  apply write64_outside
  intro i hi eq
  subst a;exact off (inside room hi)

theorem sameRead {a : Address} (h : l.cells a = m.cells a) : l.read8 a = m.read8 a := by
  simp only [Memory.read8,h]

theorem wroteLane (m : Memory) (a v : Address) (i : Nat) (hi : i < 5) :
    (m.write64 a v).read8 (atByte a i) = (Quic.MaskHeader.lane v i).toBitVec := by
  rw [←laneRead (m.write64 a v).read8 a i hi,←wordRead,word_roundtrip]

theorem firstWritten (m : Memory) (a : Address) (x : BitVec 8) :
    (m.write64 a (x.setWidth 64)).read8 a = x := by
  simpa [Quic.MaskHeader.lane,atByte,BitVec.setWidth_setWidth_of_le] using
    wroteLane m a (x.setWidth 64) 0 (by decide)

structure Filling (base : Address) (s t : State) (pc k : Nat) : Prop where
  rip : t.pc = atByte base pc
  live : t.status = .Running
  sp : t.sp = stack s
  buf : reg t 20 = reg s 1
  pn : reg t 21 = reg s 2
  work : reg t 24 = reg s 4
  dst : reg t 0 = (pointers s).hp.sample
  count : reg t 1 = (pointers s).count
  mask : reg t 2 = (pointers s).hp.mask
  window : reg t 10 = (pointers s).window
  stable : Stable s t.mem
  data : Gathering (bottom s) 1728 (pointers s) s.mem.read8 t.mem.read8 k

def firstLog (base : Address) (s : State) : List Event :=
  [⟨base+224,4,[(.write,(pointers s).count,8)]⟩,⟨base+228,4,[(.read,reg s 1,1)]⟩,
   ⟨base+232,4,[(.write,(pointers s).hp.sample,8)]⟩,⟨base+236,4,[]⟩]

theorem firstPath (e : Entry os base s) (fit : (pointers s).fits) (h : Pointed base s t) :
    ∃ u, Path (win os) base t (firstLog base s) u ∧ Filling base s u 240 0 := by
  let v56 := t
  have c56 := h.pc
  have write : t.mem.canWrite (reg t 1) 8 = true := by
    rw [Quic.MessageHash.ARM64.writable h.stable.keep,h.count]
    change s.mem.canWrite (atByte (atByte (reg s 4) 3368) 8) 8 = true
    rw [plus];exact e.workWrite _ _ (by decide)
  have p56 := one (s:=v56) (k:=56) (h.stable.code e) (by decide) c56 h.live (dec56 (win os)) (op56_eq _ _ write)
  let v57 := op56 v56
  have c57 : v57.pc = base+228 := by
    change v56.pc+4 = _
    rw [c56,BitVec.add_assoc];rfl
  have mem : v57.mem = t.mem.write64 (pointers s).count (reg t 26) := by
    change t.mem.write64 (reg t 1) _ = _
    rw [h.count]
  have first : ∀ a, ¬within (pointers s).count 8 a → v57.mem.cells a = t.mem.cells a := by
    rw [mem];exact wordOther _ _ e.buffers.count.bound
  have f : Stable s v57.mem :=
    h.stable.nextSample e (store64 (keep _)) fun a off => first _ fun hit => off (e.buffers.countInside hit)
  have count : Counted (bottom s) 1728 (pointers s) s.mem.read8 v57.mem.read8 := by
    refine h.masked.counted e.buffers ?_ (fun a off => sameRead (first a off))
    rw [←wordRead,mem,word_roundtrip,h.width]
  have read : v57.mem.canRead (reg t 20) 1 = true := by
    apply f.keep.readable
    rw [h.buf]
    have good : (reg s 2).toNat+20 ≤ (reg s 3).toNat := fit
    simpa [offset] using e.packetRead 0 1 (by omega)
  have dest : v57.mem.canWrite (reg t 0) 8 = true := by
    rw [Quic.MessageHash.ARM64.writable f.keep,h.dst]
    exact e.workWrite 3368 8 (by decide)
  have p57 := one (s:=v57) (k:=57) (f.code e) (by decide) c57 h.live (dec57 (win os)) (op57_eq _ _ read)
  let v58 := op57 v57
  have c58 : v58.pc = base+232 := by
    change v57.pc+4 = _
    rw [c57,BitVec.add_assoc];rfl
  have p58 := one (s:=v58) (k:=58) (f.code e) (by decide) c58 h.live (dec58 (win os)) (op58_eq _ _ dest)
  let v59 := op58 v58
  have c59 : v59.pc = base+236 := by
    change v58.pc+4 = _
    rw [c58,BitVec.add_assoc];rfl
  have mem2 : v59.mem = v57.mem.write64 (pointers s).hp.sample (reg v58 9) := by
    change v57.mem.write64 (reg t 0) _ = _
    rw [h.dst]
  have second : ∀ a, ¬within (pointers s).hp.sample 8 a → v59.mem.cells a = v57.mem.cells a := by
    rw [mem2];exact wordOther _ _ (by have := e.buffers.dst.bound;omega)
  have g : Stable s v59.mem :=
    f.nextSample e (store64 (keep _)) fun a off => second _ (by unfold within at *;omega)
  have p59 := one (s:=v59) (k:=59) (g.code e) (by decide) c59 h.live (dec59 (win os)) (op59_eq _ _)
  let v60 := op59 v59
  have c60 : v60.pc = base+240 := by
    change v59.pc+4 = _
    rw [c59,BitVec.add_assoc];rfl
  change Path _ _ _ [⟨base+224,4,[(.write,reg t 1,8)]⟩] _ at p56
  change Path _ _ _ [⟨base+228,4,[(.read,reg t 20,1)]⟩] _ at p57
  change Path _ _ _ [⟨base+232,4,[(.write,reg t 0,8)]⟩] _ at p58
  rw [h.count] at p56
  rw [h.buf] at p57
  rw [h.dst] at p58
  refine ⟨v60,p56.trans (p57.trans (p58.trans p59)),c60,h.live,h.sp,h.buf,h.pn,h.work,
    h.dst,h.count,h.mask,?_,g,count.beginWindow (u:=v59.mem.read8) e.buffers fit ?_
      (fun a off => sameRead (second a off))⟩
  · change reg t 20+reg t 21 = _
    rw [h.buf,h.pn];rfl
  · rw [mem2]
    change (v57.mem.write64 _ ((v57.mem.read8 (reg t 20)).setWidth 64)).read8 _ = _
    rw [firstWritten,h.buf];rfl

end Quic.Unprotect.ARM64
