import Proofs.QuicExpandLabelARM64Restore
import Proofs.QuicExpandLabelEncoding
import Proofs.QuicCopyARM64

namespace Quic.ExpandLabel.ARM64
open Quic.HkdfExtract
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}

structure Local (s : State) (m : Memory) : Prop where
  stable : Stable s m
  unchanged : ∀ a, stackFree s a → m.cells a = s.mem.cells a

theorem initial (e : Entry os base s) : Local s (saves s 6) := by
  have r : Retained s.mem (saves s 6) := (prefixPath e).keeps
  refine ⟨⟨r,fun _ _ => rfl⟩,?_⟩
  intro a sep
  apply savedAway s 6 (by decide)
  rintro i hi rfl
  exact slotBusy e hi sep

abbrev spot (s : State) (i : Nat) := atByte (bottom s) i

theorem Entry.low (e : Entry os base s) : (bottom s).toNat = s.sp.toNat - 1408 :=
  minusNat s.sp 1408 e.room

theorem Entry.off (e : Entry os base s) : stackFree s a ↔ ¬ within (bottom s) 1408 a := by
  have := e.room
  rw [stackFree,within,e.low]
  omega

theorem Entry.stack (e : Entry os base s) : Stack (bottom s) 1408 := by
  have := e.room
  have := spMod e
  constructor <;> rw [e.low] <;> omega

theorem workSpot (s : State) : work s = spot s 832 := by
  unfold work spot atByte bottom;bv_omega

theorem workAdd (s : State) (i : Nat) :
    work s + BitVec.ofNat 64 i = spot s (832+i) := by rw [workSpot];exact plus _ _ _

theorem workAlign (e : Entry os base s) (sp : t.sp = work s) : t.spAligned = true := by
  apply aligned
  rw [sp,workSpot];exact e.stack.mod16 (by decide)

theorem Local.code (h : Local s m) (e : Entry os base s) : HasImage (win os) base m :=
  h.stable.code e

theorem Local.permit (h : Local s m) (e : Entry os base s) (fit : i+k ≤ 1408) :
    m.canWrite (spot s i) k = true :=
  (writable h.stable.keep _ _).trans (e.stackWrite i k fit)

theorem Local.read (h : Local s m) (e : Entry os base s) (fit : i+k ≤ 1408) :
    m.canRead (spot s i) k = true :=
  h.stable.keep.readable _ _ (e.stackRead i k fit)

theorem Local.source (h : Local s m) (e : Entry os base s)
    (g : Span (bottom s) 1408 src n) (fit : i < n) :
    m.read8 (atByte src i) = s.mem.read8 (atByte src i) := by
  simp only [Memory.read8,h.unchanged _ (e.off.mpr (g.away fit))]

structure Changed (s : State) (i n : Nat) (m l : Memory) : Prop where
  keep : Retained m l
  cells : ∀ a, ¬ within (spot s i) n a → l.cells a = m.cells a

theorem Changed.delta (d : Changed s i n m l) :
    Delta (bottom s) i n m.read8 l.read8 := by
  intro p sep
  simp only [Memory.read8,d.cells p sep]

theorem Local.next (h : Local s m) (e : Entry os base s)
    (d : Changed s i n m l) (hi : i+n ≤ 1408) (pos : i < 1408)
    (sep : i+n ≤ 1296 ∨ 1392 ≤ i) : Local s l := by
  have outside (a : Address) (ha : stackFree s a) : l.cells a = m.cells a :=
    d.cells a fun hit => e.off.mp ha (e.stack.sub (i:=i) (j:=n) pos hi a hit)
  refine ⟨⟨h.stable.keep.trans d.keep,?_⟩,fun a ha => (outside a ha).trans (h.unchanged a ha)⟩
  intro p hp
  refine Eq.trans ?_ (h.stable.frame p hp)
  rcases hp with free | spill
  · exact outside p free.1
  · apply d.cells
    unfold spot
    rw [within,e.stack.index pos,e.low]
    have := e.room
    omega

theorem stored (e : Entry os base s) (m : Memory) (v : Address) (fit : i+8 ≤ 1408) :
    Changed s i 8 m (m.write64 (spot s i) v) := by
  refine ⟨store64 (keep _),?_⟩
  intro p off
  apply write64_outside
  intro j hj eq
  subst p
  exact off (inside (e.stack.segment (by omega) fit) hj)

theorem wordKept (e : Entry os base s) (d : Changed s i n m l)
    (start : i < 1408) (bound : k+8 ≤ 1408) (apart : i+n ≤ k ∨ k+8 ≤ i) :
    l.read64 (spot s k) = m.read64 (spot s k) := by
  apply read64_agrees
  intro q hq
  apply d.cells
  exact fun hit => e.stack.avoid (i:=i) (j:=n) (k:=k) (l:=8) start bound apart hit q hq rfl

structure At (base : Address) (s t : State) (off : Nat) : Prop where
  pc : t.pc = atByte base off
  live : t.status = .Running
  sp : t.sp = work s
  fixed : Stable s t.mem

end Quic.ExpandLabel.ARM64
