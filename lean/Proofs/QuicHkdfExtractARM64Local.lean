import Proofs.QuicHkdfExtractARM64Restore
import Proofs.QuicZeroARM64
import Proofs.QuicCopyARM64

namespace Quic.HkdfExtract.ARM64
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

theorem Entry.low (e : Entry os base s) : (bottom s).toNat = s.sp.toNat - 1200 :=
  minusNat s.sp 1200 e.room

theorem Entry.off (e : Entry os base s) : stackFree s a ↔ ¬ within (bottom s) 1200 a := by
  have := e.room
  rw [stackFree,within,e.low]
  omega

theorem Entry.stack (e : Entry os base s) : Stack (bottom s) 1200 := by
  have := e.room
  have := spMod e
  constructor <;> rw [e.low] <;> omega

theorem workSpot (s : State) : work s = spot s 816 := by
  unfold work spot atByte bottom;bv_omega

theorem workAdd (s : State) (i : Nat) :
    work s + BitVec.ofNat 64 i = spot s (816+i) := by rw [workSpot];exact plus _ _ _

theorem workAlign (e : Entry os base s) (sp : t.sp = work s) : t.spAligned = true := by
  apply aligned
  rw [sp,workSpot];exact e.stack.mod16 (by decide)

theorem Local.code (h : Local s m) (e : Entry os base s) : HasImage (win os) base m :=
  h.stable.code e

theorem Local.permit (h : Local s m) (e : Entry os base s) (fit : i+k ≤ 1200) :
    m.canWrite (spot s i) k = true :=
  (writable h.stable.keep _ _).trans (e.stackWrite i k fit)

theorem Local.read (h : Local s m) (e : Entry os base s) (fit : i+k ≤ 1200) :
    m.canRead (spot s i) k = true :=
  h.stable.keep.readable _ _ (e.stackRead i k fit)

theorem Local.source (h : Local s m) (e : Entry os base s)
    (g : Source (bottom s) 1200 src) (ne : src ≠ 0) (fit : i < 32) :
    m.read8 (atByte src i) = s.mem.read8 (atByte src i) := by
  simp only [Memory.read8,h.unchanged _ (e.off.mpr (g.away ne fit))]

structure Changed (s : State) (i n : Nat) (m l : Memory) : Prop where
  keep : Retained m l
  cells : ∀ a, ¬ within (spot s i) n a → l.cells a = m.cells a

theorem Changed.delta (d : Changed s i n m l) :
    Delta (bottom s) i n m.read8 l.read8 := by
  intro p sep
  simp only [Memory.read8,d.cells p sep]

theorem Local.next (h : Local s m) (e : Entry os base s)
    (d : Changed s i n m l) (hi : i+n ≤ 1200) (pos : i < 1200)
    (sep : i+n ≤ 1088 ∨ 1184 ≤ i) : Local s l := by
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

theorem stored (e : Entry os base s) (m : Memory) (v : Address) (fit : i+8 ≤ 1200) :
    Changed s i 8 m (m.write64 (spot s i) v) := by
  refine ⟨store64 (keep _),?_⟩
  intro p off
  apply write64_outside
  intro j hj eq
  subst p
  exact off (inside (e.stack.segment (by omega) fit) hj)

theorem wordKept (e : Entry os base s) (d : Changed s i n m l)
    (start : i < 1200) (bound : k+8 ≤ 1200) (apart : i+n ≤ k ∨ k+8 ≤ i) :
    l.read64 (spot s k) = m.read64 (spot s k) := by
  apply read64_agrees
  intro q hq
  apply d.cells
  exact fun hit => e.stack.avoid (i:=i) (j:=n) (k:=k) (l:=8) start bound apart hit q hq rfl

theorem headerKept (e : Entry os base s) (d : Changed s i n m l)
    (start : i < 1200) (bound : k+24 ≤ 1200) (apart : i+n ≤ k ∨ k+24 ≤ i)
    (h : Header m.read64 (spot s k)) : Header l.read64 (spot s k) := by
  apply h.keep
  intro q hq
  unfold spot
  rw [plus]
  exact wordKept e d start (by omega) (by omega)

structure At (base : Address) (s t : State) (off : Nat) : Prop where
  pc : t.pc = atByte base off
  live : t.status = .Running
  sp : t.sp = work s
  salt : reg t 19 = reg s 0
  ikm : reg t 20 = reg s 1
  dst : reg t 21 = reg s 2
  fixed : Local s t.mem

end Quic.HkdfExtract.ARM64
