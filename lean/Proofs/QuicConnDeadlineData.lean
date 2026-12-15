import Proofs.QuicConnDeadlineGrants

namespace Quic.ConnDeadline
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile)
open Quic.Lookup (atByte Within member)
variable {p : Profile} {d : Data p}

theorem destination (d : Data p) (off delta : Address)
    (ok : Linked.entry p + off + delta = WakeAt.Registered.linkedEntry p) :
    d.entry + off + delta = d.target := by
  rw [← d.dest 0,(d.ch 0).entryIdentity,d.callee,d.slide,← d.pc,d.l.entryIdentity,d.origin,← ok]
  bv_omega

theorem projection (d : Data p) (initial current : Address → Address)
    (old : d.t = d.project initial)
    (read : ∀ r ∈ [d.connection,d.header], ∀ a, Within ⟨a,8⟩ r → current a = initial a)
    (h : Loans d) : d.t = d.project current := by
  have x (i : Nat) (hi : i+8 ≤ 2520) : current (atByte d.conn i) = initial (atByte d.conn i) :=
    read d.connection (by simp) _ (portion h.conn hi)
  have y (i : Nat) (hi : i+8 ≤ 216) : current (atByte d.node i) = initial (atByte d.node i) :=
    read d.header (by simp) _ (portion h.node hi)
  rw [old]
  unfold Args.project
  congr 1
  · exact (x 8 (by decide)).symm
  · exact (x 72 (by decide)).symm
  · exact (x 2304 (by decide)).symm
  · exact (x 2312 (by decide)).symm
  · exact (x 2336 (by decide)).symm
  · exact (x 2344 (by decide)).symm
  · exact (x 2008 (by decide)).symm
  · exact (x 1384 (by decide)).symm
  · exact (x 2328 (by decide)).symm
  · exact (y 104 (by decide)).symm
  · exact (y 208 (by decide)).symm

theorem savedInput (h : Loans d) (j : Fin 8) (x86 : p.stack = 8) :
    (Region.mk d.base 8).Disjoint ⟨d.candidate p j,8⟩ := by
  have stk : Within ⟨d.base,8⟩ d.stack := by
    simpa [atByte] using portion h.stackOk (i := 0) (n := 8)
      (by change 0 + 8 ≤ frameSize p + p.stack;rw [x86];omega)
  have conn (i : Nat) (hi : i+8 ≤ 2520) :
      (Region.mk d.base 8).Disjoint ⟨atByte d.conn i,8⟩ :=
    fun _ a b => h.inputs.1 _ (stk.sub a) ((portion h.conn hi).sub b)
  match j with
  | ⟨0,_⟩ => exact fun _ a b => h.inputs.2 _ (stk.sub a) ((portion h.node (i := 208) (n := 8) (by change 208+8 ≤ 216;decide)).sub b)
  | ⟨1,_⟩ => exact conn 2304 (by decide)
  | ⟨2,_⟩ => exact conn 2312 (by decide)
  | ⟨3,_⟩ => exact conn 2336 (by decide)
  | ⟨4,_⟩ => exact conn 2344 (by decide)
  | ⟨5,_⟩ => exact conn 2008 (by decide)
  | ⟨6,_⟩ => exact conn 1384 (by decide)
  | ⟨7,_⟩ =>
    have tmp : tempOffset p = 8 := by cases p <;> first | rfl | contradiction
    intro v a b
    change (Region.mk (atByte d.base (tempOffset p)) 8).Contains v at b
    rw [tmp] at b
    have f := h.stack
    have hb : d.base.toNat+8 < 2^64 := by simp only [Data.stack,x86] at f;omega
    have lt : v.toNat < d.base.toNat + 8 := a.2
    have ge : (atByte d.base 8).toNat ≤ v.toNat := b.1
    rw [Lookup.disp hb] at ge
    omega

end Quic.ConnDeadline
