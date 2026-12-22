import Proofs.QuicFinishedMacARM64Invoke

namespace Quic.FinishedMac.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta Header inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


variable {delta : Address}

open Quic.MessageHash (payload hashLen addOffset)
open Quic.MessageHash.ARM64 (RunTo runKeeps)
open Quic.ExpandLabel (collect_eq)

structure Resident (base : Address) (s : State) (m : Memory) : Prop where
  stable : Stable s m
  headers : Headers s m
  result : Hashed (bottom s) 1792 (pointers base s) (count s) s.mem.read8 m.read8

structure Ready (base : Address) (s t : State) (n : Nat) : Prop where
  pc : t.pc = atByte base n
  live : t.status = .Running
  sp : t.sp = work s
  dst : reg t 22 = reg s 1
  tlsPtr : reg t 20 = tls s
  data : Resident base s t.mem

theorem ForHash.resume (h : ForHash base s t) (e : Entry os base s) {pre body post}
    (run : RunTo (hashPC base) delta t u pre body post) : Ready base s u 148 := by
  have keep := h.fixed.stable.keep.trans (runKeeps run)
  obtain ⟨v,rfl,_,_,_,_,_,_,_,_,w,_,_,⟨_,rfl⟩,_,pc,sp,live,_,regs,frame,out⟩ := run
  let z := restoreFull (hashPC base) w
  have same (p : Address) (off : ¬within (bottom s) 1408 p) (d : ¬within (tls s+616) 32 p) :
      z.mem.cells p = t.mem.cells p :=
    frame p (h.away e p off d).1 (h.away e p off d).2
  have room := e.room
  have lo := e.low
  have stack (i : Nat) (start : 1408 ≤ i) (hi : i < 1792) :
      z.mem.cells (spot s i) = t.mem.cells (spot s i) := by
    apply same _ _ (e.noDigest (inside e.stack.fits hi))
    rw [within,e.stack.index hi];omega
  have stable : Stable s z.mem := by
    refine ⟨keep,?_⟩
    intro p hp
    apply Eq.trans _ (h.fixed.stable.frame _ hp)
    apply same
    · rcases hp with f|stk
      · exact fun hit => e.off.mp f.1 ⟨hit.1,by have := hit.2;omega⟩
      · unfold within;omega
    · rcases hp with f|stk
      · exact f.2.1
      · exact e.noDigest (by unfold within;omega)
  refine ⟨pc.trans h.link,live,sp.trans h.sp,(regs 3).trans h.dst,(regs 1).trans h.tlsPtr,
    stable,h.headers.frame (fun i a b _ => stack i a (by omega)),
    hashed e.buffers e.length h.result ?_ ?_ ?_⟩
  · intro i hi
    rw [hashLen] at hi
    have eq := out i hi
    rw [h.arg] at eq
    have len := h.length e
    rw [Native.countAt,h.arg] at len
    have digestEq : (Quic.TlsHash.ARM64.digest t.mem (tls s+704+24) (count s)).toList =
        Quic.MessageHash.hashed (payload t.mem.read8 (tls s) (count s)) := by
      rw [BitVec.add_assoc]
      unfold Quic.TlsHash.ARM64.digest Quic.MessageHash.hashed payload
      simp [Quic.TlsHash.ARM64.bytes,Quic.MessageHash.collect,Quic.MessageHash.offset]
    rw [len,digestEq] at eq
    change UInt8.ofNat (z.mem.read8 (Quic.MessageHash.offset (tls s) 616 + BitVec.ofNat 64 i)).toNat = _ at eq
    rw [addOffset] at eq
    change z.mem.read8 (Quic.MessageHash.offset (tls s) (616+i)) =
      (Quic.MessageHash.hashed (payload t.mem.read8 (tls s) (count s)))[i]!.toBitVec
    rw [← eq]
    simp
  · apply collect_eq
    intro i hi
    change z.mem.read8 (atByte (spot s 1432) i) = t.mem.read8 (atByte (spot s 1432) i)
    unfold spot
    rw [plus]
    simp only [Memory.read8,stack (1432+i) (by omega) (by omega),spot]
  · intro p off d
    have small : ¬within (bottom s) 1408 p := fun hit => off ⟨hit.1,by have := hit.2;omega⟩
    change z.mem.read8 p = _
    simp only [Memory.read8,same p small d]

#print axioms ForHash.resume

end Quic.FinishedMac.ARM64
