import Proofs.QuicFinishedMacARM64Copy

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

open Quic.ExpandLabel (collect_eq)

theorem Packed.scratch (h : Packed base s m) (e : Entry os base s)
    (d : Changed s 1520 8 m l) : Packed base s l := by
  refine ⟨h.stable.next e d (by decide) (by decide) (by decide),
    h.headers.keep e d (by decide) (by decide) (by decide),
    (collect_eq (d.delta.payload e.stack (k:=1432) (by decide) (by decide) (by decide))).trans h.result.key,
    (collect_eq (d.delta.payload e.stack (k:=1488) (by decide) (by decide) (by decide))).trans h.result.message,
    ?_,fun _ a b => (d.delta.outside e.stack (by decide) (by decide) a).trans (h.result.frame _ a b)⟩
  intro q hq
  have hit := hq
  rw [digestLength] at hit
  rw [d.delta.outside e.stack (by decide) (by decide) (digestRange e.buffers hit).1]
  exact h.result.digest q hq

structure Scratch (base : Address) (s t : State) : Prop extends AfterCopy base s t 256 where
  size : t.mem.read64 (spot s 1520) = 160

def reloadLog (base : Address) (s : State) : List Event :=
  [⟨base+192,4,[(.read,work s+376,8)]⟩,⟨base+196,4,[]⟩,
   ⟨base+248,4,[]⟩,⟨base+252,4,[(.write,work s+112,8)]⟩]

theorem reload (e : Entry os base s) (h : AfterCopy base s t 192) :
    ∃ u, Path (win os) base t (reloadLog base s) u ∧ Scratch base s u := by
  have code := h.data.stable.code e
  have aligned := workAlign e h.sp
  have read : t.mem.canRead (t.sp+376) 8 = true := by
    rw [h.sp,show work s+376 = spot s 1784 from workAdd s 376]
    exact h.data.stable.read e (by decide)
  have pc48 : t.pc = base+192 := h.pc
  have p48 := one (s:=t) (k:=48) code (by decide) pc48 h.live (dec48 (win os))
    (op48_eq _ t aligned read)
  change Path (win os) base t [⟨base+192,4,[(.read,t.sp+376,8)]⟩] _ at p48
  rw [h.sp] at p48
  let z49 := op48 t
  have pc49 : z49.pc = base+196 := by
    change t.pc+4 = _
    rw [pc48,BitVec.add_assoc];rfl
  have p49 := one (s:=z49) (k:=49) code (by decide) pc49 h.live (dec49 (win os)) (op49_eq _ z49)
  let z62 := op49 z49
  have pc62 : z62.pc = base+248 := by
    change z49.pc+52 = _
    rw [pc49,BitVec.add_assoc];rfl
  have p62 := one (s:=z62) (k:=62) code (by decide) pc62 h.live (dec62 (win os)) (op62_eq _ z62)
  let z63 := op62 z62
  have pc63 : z63.pc = base+252 := by
    change z62.pc+4 = _
    rw [pc62,BitVec.add_assoc];rfl
  have addr : z63.sp+112 = spot s 1520 := by
    change t.sp+112 = _
    rw [h.sp];exact workAdd s 112
  have write : z63.mem.canWrite (z63.sp+112) 8 = true := by
    rw [addr];exact h.data.stable.permit e (by decide)
  have p63 := one (s:=z63) (k:=63) code (by decide) pc63 h.live (dec63 (win os))
    (op63_eq _ z63 aligned write)
  change Path (win os) base z63 [⟨base+252,4,[(.write,t.sp+112,8)]⟩] _ at p63
  rw [h.sp] at p63
  have mem : (op63 z63).mem = t.mem.write64 (spot s 1520) 160 := by rw [← addr];rfl
  have d : Changed s 1520 8 t.mem (op63 z63).mem := by rw [mem];exact stored e _ _ (by decide)
  refine ⟨op63 z63,p48.trans (p49.trans (p62.trans p63)),⟨?_,h.live,h.sp,h.dst,h.data.scratch e d⟩,?_⟩
  · change z63.pc+4 = _
    rw [pc63,BitVec.add_assoc];rfl
  · rw [mem,word_roundtrip]

end Quic.FinishedMac.ARM64
