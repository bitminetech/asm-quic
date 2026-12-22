import Proofs.QuicExpandLabelARM64Route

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
variable {n ret : Nat} {src dst : Address} {l : Memory}

variable {pc : Nat} {start : State}

open Crypto.ARM64.Imported (caller_region_write)

theorem inputTransfer (e : Entry os base s) (g : Span (bottom s) 1408 src n)
    (read : Readable s.mem src n) (bound : n ≤ 32) (fit : k+n ≤ 992) :
    Transfer s src (spot s k) n ∧
    (∀ p, within src n p → ¬ within (spot s 1392) 16 p) ∧
    (∀ p, within (spot s k) n p → ¬ within (spot s 1392) 16 p) := by
  have sub := e.stack.sub (i:=k) (j:=n) (k:=1408) (by omega) (by omega)
  refine ⟨⟨by omega,g.bound,e.stack.segment (by omega) (by omega),
    fun p hit inSrc => g.apart p inSrc (sub p hit),?_,read,?_⟩,
    fun p hit other => g.apart p hit (e.stack.sub (i:=1392) (j:=16) (by decide) (by decide) _ other),?_⟩
  · rintro p hit (outside|spill)
    · exact e.off.mp outside.1 (sub p hit)
    · rw [within,e.stack.index (by omega),e.low] at hit
      have := e.room
      omega
  · intro i j h
    change s.mem.canWrite (atByte (spot s k) i) j = true
    rw [plus];exact e.stackWrite _ _ (by omega)
  · intro p hit other
    rw [within,e.stack.index (by omega)] at hit
    rw [within,e.stack.index (by decide)] at other
    omega

theorem outputTransfer (e : Entry os base s) (g : Span (bottom s) 1408 dst n)
    (write : ∀ p, within dst n p → s.mem.canWrite p 1 = true)
    (output : dst = reg s 6) (size : n = (reg s 5).toNat) (bound : n ≤ 64) :
    Transfer s (spot s 1232) dst n ∧
    (∀ p, within (spot s 1232) n p → ¬ within (spot s 1392) 16 p) ∧
    (∀ p, within dst n p → ¬ within (spot s 1392) 16 p) := by
  refine ⟨⟨bound,e.stack.segment (by decide) (by omega),g.bound,?_,?_,?_,?_⟩,?_,
    fun p hit other => g.apart p hit (e.stack.sub (i:=1392) (j:=16) (by decide) (by decide) _ other)⟩
  · exact fun p h hp => g.apart p h (e.stack.sub (i:=1232) (j:=n) (by decide) (by omega) _ hp)
  · rintro p hit (outside|spill)
    · rw [output,size] at hit;exact outside.2 hit
    · have := g.apart p hit
      rw [within,e.low] at this
      have := e.room
      omega
  · intro i j h
    change s.mem.canRead (atByte (spot s 1232) i) j = true
    rw [plus];exact e.stackRead _ _ (by omega)
  · exact fun i j h => caller_region_write s.mem ⟨dst,n⟩ g.bound write i j h
  · intro p hit other
    rw [within,e.stack.index (by decide)] at hit other
    omega

theorem Moved.localState (e : Entry os base s) (h : Moved s t u src (spot s k) n)
    (stable : Stable s u.mem) (initial : Local s t.mem) (fit : k+n ≤ 992) : Local s u.mem := by
  refine ⟨stable,?_⟩
  intro p off
  refine (h.cells p ?_ ?_).trans (initial.unchanged p off)
  · exact fun hp => e.off.mp off (e.stack.sub (i:=k) (j:=n) (by omega) (by omega) _ hp)
  · exact fun hp => e.off.mp off (e.stack.sub (i:=1392) (j:=16) (by decide) (by decide) _ hp)

theorem Moved.contents (e : Entry os base s) (h : Moved s t u src dst n)
    (initial : Local s t.mem) (g : Span (bottom s) 1408 src n) :
    collect u.mem.read8 dst n = collect s.mem.read8 src n :=
  collect_eq (fun i hi => (h.data i hi).trans (initial.source e g hi))

end Quic.ExpandLabel.ARM64
