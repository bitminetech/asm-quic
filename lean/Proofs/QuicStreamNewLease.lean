import Proofs.QuicStreamNewKey

namespace Quic.StreamNew.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event inside)
open Quic.StreamFree.Registered (submem subvalid subinside)

variable {prof : Profile} {p : Buffers} {mem m t : Bytes} {l : Layout} {v w x : Address}
  {pick : Option Nat}


theorem ordered {a b : Address} {n k : Nat} (h : a.toNat + n ≤ b.toNat) :
    (Region.mk a n).Disjoint ⟨b,k⟩ := by
  intro z ha hb
  exact Nat.not_lt.mpr (Nat.le_trans h hb.1) ha.2

theorem Geometry.stackSlot (_g : Geometry prof p) :
    inside (p.stackRead prof) (p.stackBase prof) prof.stack := by
  unfold Buffers.stackRead inside
  dsimp
  omega

theorem Geometry.tableCountApart (g : Geometry prof p) (room : Room p l) :
    (Region.mk (ptr p l.base.table) (l.count * StreamAt.stride)).Disjoint ⟨ptr p 936,8⟩ := by
  have lo : 944 ≤ l.base.table := by
    unfold StreamFree.Layout.table StreamAt.tableOffset
    omega
  have h : (ptr p 936).toNat + 8 ≤ (ptr p l.base.table).toNat := by
    rw [g.tableAddress room, g.address (d := 936) (n := 8) room.metadata (by decide)]
    omega
  exact fun z ht hc => ordered h z hc ht

theorem Geometry.allocReturn (g : Geometry prof p) :
    ¬ (p.alloc prof).Contains (resume prof p (allocOff prof)) := by
  intro child
  have here := g.site .wrapper (d := allocOff prof + prof.callLength)
    (by change _ < (fetchImage prof).length; cases prof <;> decide +kernel)
  have bad := g.unique_part (k := .wrapper) (j := .alloc) here child
  contradiction

theorem Geometry.allocLease (g : Geometry prof p) (room : Room p l)
    (align : p.sp.toNat % 8 = 0) (pick : Option Nat) :
    AllocSlot.Registered.Leases (key prof p l pick) (allocText prof) prof.stack := by
  obtain ⟨arg, out⟩ := g.cells align
  have cnt := g.state (off := 936) (w := 8) room.metadata (by decide)
  have tab := g.tableInside room
  have ac : p.alloc prof ∈ p.images prof := Part.member .alloc prof p
  have aw := g.stateApart _ List.mem_cons_self
  have text := g.stateApart _ (List.mem_cons_of_mem _ ac)
  have tableAlign : (ptr p l.base.table).toNat % 8 = 0 := by
    rw [g.tableAddress room]
    have := g.aligned.1
    unfold StreamFree.Layout.table StreamAt.tableOffset
    omega
  refine ⟨Or.inr rfl, ?_, ?_, ?_, ?_, g.allocReturn⟩
  · simp only [List.forall_mem_cons]
    exact ⟨subvalid g.stateValid tab, out.fit, subvalid g.stateValid cnt, arg.fit,
      g.codeValid _ ac, subvalid g.stackValid g.stackSlot, by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨tableAlign, g.stateAligned room.metadata (by decide), arg.aligned, out.aligned, by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨fun z h k => aw z (submem tab h) (submem out.read k), g.tableCountApart room,
      fun z h k => aw z (submem tab h) (submem arg.read k),
      fun z h k => text z (submem tab h) k,
      fun z h k => aw z (submem tab h) (submem g.stackSlot k), by simp⟩
  · simp only [List.forall_mem_cons]
    have order := g.order
    have gap : (p.stackBase prof).toNat + prof.stack ≤ (outCell prof p).toNat := by omega
    exact ⟨fun z h k => aw z (submem cnt k) (submem out.read h),
      fun z h k => ordered (Nat.le_of_eq order.2) z k h,
      fun z h k => g.stackApart _ ac z (submem out.read h) k,
      fun z h k => ordered gap z k h, by simp⟩

end Quic.StreamNew.Registered
