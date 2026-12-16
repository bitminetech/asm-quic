import Proofs.QuicDiscardSpaceFields
import Proofs.QuicDiscardSpaceLoans

namespace Quic.DiscardSpace.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.HeapFree.Registered (inside)

set_option maxRecDepth 30000
set_option maxHeartbeats 1900000

variable {p : Buffers} {mem : Bytes} {pr : Profile}

def Buffers.selector (p : Buffers) := p.request + 8

theorem Geometry.selector_nat (g : Geometry pr p) :
    p.selector.toNat = p.request.toNat + 8 :=
  offset_nat g.inputValid (by decide : 8 + 8 ≤ 16) (by decide : 0 < 8)

theorem Geometry.selector_area (g : Geometry pr p) :
    inside p.input p.selector 8 :=
  inside_offset g.inputValid (by decide : 8 + 8 ≤ 16) (by decide : 0 < 8)

theorem Geometry.selector_valid (g : Geometry pr p) : (Region.mk p.selector 8).Valid :=
  Nat.le_trans g.selector_area.2 g.inputValid

theorem Geometry.selector_align (g : Geometry pr p) : p.selector.toNat % 8 = 0 := by
  rw [g.selector_nat,Nat.add_mod,g.aligned.2] <;> rfl

theorem Geometry.selector_protected (g : Geometry pr p) (i : Nat) (hi : i < 8) :
    ¬ mutable pr p (p.selector + BitVec.ofNat 64 i) :=
  g.protect_input (Quic.HeapAlloc.Registered.offset_in g.inputValid g.selector_area hi)

theorem valid_space (h : Input mem p) : (spaceWord mem p).toNat < 3 := by
  rw [space_nat]
  have v := h.selection
  simp only [DropSpaceRecords.decode] at v
  exact v

end Quic.DiscardSpace.Registered
