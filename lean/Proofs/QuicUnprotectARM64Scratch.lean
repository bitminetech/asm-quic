import Proofs.QuicUnprotectARM64Guard
import Proofs.QuicSendVNAlign
import Proofs.QuicUnprotectTransfer
import Expected.QuicUnprotectARM64CopyEntry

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

structure Changed (s : State) (i n : Nat) (m l : Memory) : Prop where
  keep : Retained m l
  cells : ∀ a, ¬ within (spot s i) n a → l.cells a = m.cells a

theorem Changed.delta (d : Changed s i n m l) :
    Delta (bottom s) i n m.read8 l.read8 := by
  intro p sep
  simp only [Memory.read8,d.cells p sep]

theorem stored (e : Entry os base s) (m : Memory) (v : Address) (fit : i+8 ≤ 1728) :
    Changed s i 8 m (m.write64 (spot s i) v) := by
  refine ⟨store64 (keep _),?_⟩
  intro p off
  apply write64_outside
  intro j hj eq
  subst p
  exact off (inside (e.stack.segment (by omega) fit) hj)

theorem wordKept (e : Entry os base s) (d : Changed s i n m l)
    (start : i < 1728) (bound : k+8 ≤ 1728) (apart : i+n ≤ k ∨ k+8 ≤ i) :
    l.read64 (spot s k) = m.read64 (spot s k) := by
  apply read64_agrees
  intro q hq
  apply d.cells
  exact fun hit => e.stack.avoid (i:=i) (j:=n) (k:=k) (l:=8) start bound apart hit q hq rfl


theorem Local.extend (h : Local s m) (e : Entry os base s)
    (d : Changed s i 8 m l) (fit : i+8 ≤ 1728) (lo : 1712 ≤ i) : Local s l := by
  refine ⟨⟨h.stable.keep.trans d.keep,?_⟩,?_⟩
  · intro a ha
    refine (d.cells a ?_).trans (h.stable.frame a ha)
    rw [spot,within,e.stack.index (by omega),e.low]
    have := e.room
    rcases ha with f|saved
    · have := f.1;unfold stackFree at this;omega
    · omega
  · intro a off
    exact (d.cells a fun hit => e.off.mp off (e.stack.sub (by omega) fit a hit)).trans (h.unchanged a off)

theorem Local.same (h : Local s m) (e : Entry os base s) (off : ¬within (bottom s) 1728 a) :
    m.read8 a = s.mem.read8 a := by
  simp only [Memory.read8,h.unchanged a (e.off.mpr off)]

theorem Stable.nextSample (h : Stable s m) (e : Entry os base s)
    (perm : Retained m l) (cells : ∀ a, ¬within (pointers s).hp.sample 16 a → l.cells a = m.cells a) :
    Stable s l := by
  refine ⟨h.keep.trans perm,?_⟩
  intro a ha
  refine (cells a ?_).trans (h.frame a ha)
  intro hit
  rcases ha with f|saved
  · exact f.2 (e.buffers.touch (Nat.le_refl _) hit)
  · apply e.buffers.dst.apart a hit
    rw [within,e.low];have := e.room;omega

structure Held (s t : State) : Prop where
  live : t.status = .Running
  sp : t.sp = stack s
  key : reg t 19 = reg s 0
  buf : reg t 20 = reg s 1
  pn : reg t 21 = reg s 2
  work : reg t 24 = reg s 4
  fixed : Local s t.mem
  dst : reg t 0 = (pointers s).hp.sample
  src : reg t 1 = (pointers s).source
  count : t.mem.read64 (spot s 1712) = 16

structure Sampled (s t : State) : Prop where
  live : t.status = .Running
  sp : t.sp = stack s
  key : reg t 19 = reg s 0
  buf : reg t 20 = reg s 1
  pn : reg t 21 = reg s 2
  work : reg t 24 = reg s 4
  stable : Stable s t.mem
  copied : Copied (bottom s) 1728 (pointers s) s.mem.read8 t.mem.read8

theorem arg96 (sp : t.sp = stack s) : t.sp+96 = spot s 1712 := by
  rw [sp];unfold spot bottom atByte stack;bv_omega

theorem arg104 (sp : t.sp = stack s) : t.sp+104 = spot s 1720 := by
  rw [sp];unfold spot bottom atByte stack;bv_omega

end Quic.Unprotect.ARM64
