import Proofs.QuicUnprotectARM64Mask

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

open Quic.CrxTouches.Registered (read64)
open Quic.MaskHeader.ARM64 (fixedTrace)

structure Unmasked (base : Address) (s t : State) : Prop where
  pc : t.pc = base+276
  live : t.status = .Running
  sp : t.sp = stack s
  buf : reg t 20 = reg s 1
  pn : reg t 21 = reg s 2
  work : reg t 24 = reg s 4
  stable : Stable s t.mem
  data : Scattering (bottom s) 1728 (pointers s) s.mem.read8 t.mem.read8 0

def maskCallLog (base : Address) : List Event := [⟨base+272,4,[]⟩]

theorem afterMask (e : Entry os base s) (g : MaskCode base s) (h : Filling base s t 272 4) :
    ∃ a u, Path (win os) base t (maskCallLog base) a ∧
      Quic.MaskHeader.ARM64.Entry (maskPC base) a ∧
      Quic.MaskHeader.ARM64.Fetched (Quic.MaskHeader.ARM64.program (maskPC base)) a
        (fixedTrace (maskPC base) a) u ∧
      (∀ r : Fin 3, Quic.MaskHeader.ARM64.ptr a (BitVec.ofNat 5 r.val) =
        (if r = 0 then (pointers s).hp.sample else if r = 1 then (pointers s).count else (pointers s).hp.mask)) ∧
      Unmasked base s u := by
  have pc : t.pc = base+272 := h.rip
  have path := one (s:=t) (k:=68) (h.stable.code e) (by decide) pc h.live (dec68 (win os)) (op68_eq _ _)
  have entry := bindMask e g h
  obtain ⟨u,exec,mem,ret,sp,live,_,regs,_⟩ := Quic.MaskHeader.ARM64.equal.1 _ _ entry
  let p := pointers s
  have out : u.mem = t.mem.write64 p.hp.sample
      (Quic.MaskHeader.referenceWord (t.mem.read64 p.hp.sample) (t.mem.read64 p.count)
                                    (t.mem.read64 p.hp.mask)) := by
    rw [mem]
    change t.mem.write64 (reg t 0) (Quic.MaskHeader.referenceWord
      (t.mem.read64 (reg t 0)) (t.mem.read64 (reg t 1)) (t.mem.read64 (reg t 2))) = _
    rw [h.dst,h.count,h.mask]
  have same : ∀ a, ¬within p.hp.sample 8 a → u.mem.cells a = t.mem.cells a := by
    rw [out];exact wordOther _ _ e.buffers.headBound
  have stable : Stable s u.mem := by
    apply h.stable.nextSample e
    · rw [out];exact store64 (keep _)
    · exact fun a off => same a (by unfold p;unfold within at *;omega)
  refine ⟨_,u,path,entry,exec,?_,?_,live,sp.trans h.sp,(regs 20 (by decide)).trans h.buf,
    (regs 21 (by decide)).trans h.pn,(regs 24 (by decide)).trans h.work,stable,
    h.data.returned ?_ (fun a off => sameRead (same a off))⟩
  · intro r
    have cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases cases with rfl|rfl|rfl
    · exact h.dst
    · exact h.count
    · exact h.mask
  · change u.pc = t.pc+4 at ret
    rw [ret,pc,BitVec.add_assoc];rfl
  · rw [←wordRead,out,word_roundtrip,wordRead,wordRead,wordRead]

#print axioms afterMask
end Quic.Unprotect.ARM64
