import Proofs.QuicUnprotectARM64Send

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

def firstOut (base : Address) (s : State) : List Event :=
  [⟨base+316,4,[(.read,(pointers s).hp.sample,1)]⟩,
   ⟨base+320,4,[(.write,reg s 1,1)]⟩,⟨base+324,4,[]⟩]

theorem sendFirst (e : Entry os base s) (fit : (pointers s).fits) (h : Sending base s t 316 4) :
    ∃ u, Path (win os) base t (firstOut base s) u ∧ Written base s u ∧ reg u 0 = 0 ∧
      Post (bottom s) 1728 (pointers s) s.mem.read8 u.mem.read8 0 := by
  let v79 := t
  have c79 : t.pc = base+316 := h.rip
  have code := h.stable.code e
  have read : t.mem.canRead (reg t 9) 1 = true := by
    apply h.stable.keep.readable
    rw [h.source];exact e.workRead 3368 1 (by decide)
  have good : (reg s 2).toNat+20 ≤ (reg s 3).toNat := fit
  have write : t.mem.canWrite (reg t 20) 1 = true := by
    rw [Quic.MessageHash.ARM64.writable h.stable.keep,h.buf]
    simpa [offset] using e.packetWrite 0 1 (by omega)
  have p79 := one (s:=v79) (k:=79) code (by decide) c79 h.live (dec79 (win os)) (op79_eq _ _ read)
  let v80 := op79 v79
  have c80 : v80.pc = base+320 := by
    change v79.pc+4 = _
    rw [c79,BitVec.add_assoc];rfl
  have p80 := one (s:=v80) (k:=80) code (by decide) c80 h.live (dec80 (win os)) (op80_eq _ _ write)
  let v81 := op80 v80
  have c81 : v81.pc = base+324 := by
    change v80.pc+4 = _
    rw [c80,BitVec.add_assoc];rfl
  change Path _ _ _ [⟨base+316,4,[(.read,reg t 9,1)]⟩] _ at p79
  change Path _ _ _ [⟨base+320,4,[(.write,reg t 20,1)]⟩] _ at p80
  rw [h.source] at p79
  rw [h.buf] at p80
  have mem : v81.mem = t.mem.write8 (reg s 1) (t.mem.read8 (pointers s).hp.sample) := by
    change t.mem.write8 (reg t 20) (((t.mem.read8 (reg t 9)).setWidth 64).setWidth 8) = _
    rw [h.source,h.buf];simp [BitVec.setWidth_setWidth_of_le]
  have same : ∀ a, a ≠ reg s 1 → v81.mem.cells a = t.mem.cells a := by
    rw [mem];intro a ne;simp only [Memory.write8,if_neg ne]
  have hit : within (pointers s).buf (pointers s).total.toNat (reg s 1) := by
    change within (reg s 1) (reg s 3).toNat (reg s 1);unfold within;omega
  have stable : Stable s v81.mem := h.stable.nextPacket e (store8 (keep _)) hit same
  have p81 := one (s:=v81) (k:=81) (stable.code e) (by decide) c81 h.live (dec81 (win os)) (op81_eq _ _)
  let v82 := op81 v81
  have c82 : v82.pc = base+328 := by
    change v81.pc+4 = _
    rw [c81,BitVec.add_assoc];rfl
  refine ⟨_,p79.trans (p80.trans p81),⟨c82,h.live,h.sp,stable⟩,rfl,
    h.data.finish (u:=v81.mem.read8) e.buffers fit ?_ (fun a ne => sameRead (same a ne))⟩
  change v81.mem.read8 (reg s 1) = _
  rw [mem];simp [Memory.write8,Memory.read8]

def sendLog (base : Address) (s : State) :=
  sendStart base ++ (sendLog0 base s ++ (sendLog1 base s ++
    (sendLog2 base s ++ (sendLog3 base s ++ (firstOut base s ++ restoreLog base (stack s))))))

theorem sendPath (e : Entry os base s) (fit : (pointers s).fits) (h : Unmasked base s t) :
    ∃ u, Path (win os) base t (sendLog base s) u ∧ Returned s u 0 := by
  obtain ⟨_,start,h0⟩ := beginSend e h
  obtain ⟨_,p0,h1⟩ := send0 e fit h0
  obtain ⟨_,p1,h2⟩ := send1 e fit h1
  obtain ⟨_,p2,h3⟩ := send2 e fit h2
  obtain ⟨_,p3,h4⟩ := send3 e fit h3
  obtain ⟨_,p4,ready,zero,post⟩ := sendFirst e fit h4
  obtain ⟨u,last,mem,sp,pc,live,status,nv⟩ := restorePath e ready
  refine ⟨u,start.trans (p0.trans (p1.trans (p2.trans (p3.trans (p4.trans last))))),
    live,pc,sp,nv,status.trans zero,?_⟩
  rw [mem];exact post

#print axioms sendPath
end Quic.Unprotect.ARM64
