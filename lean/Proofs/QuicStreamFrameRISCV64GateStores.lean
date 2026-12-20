import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64CertifyGate

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 1000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {t : RAMMachine} {slots : List (Nat × Address)}

open Quic.RISCV64.WordRAM

theorem lowStore (e : Loaded l a) (f : CallFrame a s)
    (bank : Installed .linuxRV a.b (bytes a a.initial) (bytes a s) slots)
    {d : Nat} (fit : d+8 ≤ 64) (aligned : d%8 = 0) {w : Address}
    (store : t = patchWord s (a.physical (a.b.stackBase .linuxRV + BitVec.ofNat 64 d)) w) :
    CallFrame a t ∧ Installed .linuxRV a.b (bytes a a.initial) (bytes a t) slots := by
  subst t
  have g := e.geometry
  have ok : canWrite a.b (a.b.stackBase .linuxRV + BitVec.ofNat 64 d) 8 :=
    ⟨by decide,g.lowAligned fit aligned,g.lowWrite fit⟩
  have mem := store_bytes (s := s) e (subvalid g.scratch (g.lowSlot fit)) ok w
  exact ⟨f.trans (patch_frame e s _ 8 w ok) ((RetainsRegs.refl s).wordStore _ _),
    bank.below (w := w) (g.lowSlot fit) (g.lowBefore fit) mem⟩

theorem gateStores (e : Loaded l a) (h : LiveGate a s) :
    let u := MayElicit.RVImage.afterRing (gateArgs a s)
    CallFrame a u ∧ Installed .linuxRV a.b (bytes a a.initial) (bytes a u)
      ((224,1)::saved a.initial) := by
  let u := gateArgs a s
  let low := a.b.stackBase .linuxRV
  let v1 := patchWord s (a.physical (low+48)) (u.ra)
  obtain ⟨f1,b1⟩ := lowStore e h.frame h.bank (t := v1) (d := 48)
    (w := u.ra) (by decide) (by decide) rfl
  let v2 := patchWord v1 (a.physical (low+0)) (u.conn)
  obtain ⟨f2,b2⟩ := lowStore e f1 b1 (t := v2) (d := 0)
    (w := u.conn) (by decide) (by decide) rfl
  let v3 := patchWord v2 (a.physical (low+8)) (u.packet)
  obtain ⟨f3,b3⟩ := lowStore e f2 b2 (t := v3) (d := 8)
    (w := u.packet) (by decide) (by decide) rfl
  let v4 := patchWord v3 (a.physical (low+16)) (u.space)
  obtain ⟨f4,b4⟩ := lowStore e f3 b3 (t := v4) (d := 16)
    (w := u.space) (by decide) (by decide) rfl
  let v5 := patchWord v4 (a.physical (low+24)) (u.needs)
  obtain ⟨f5,b5⟩ := lowStore e f4 b4 (t := v5) (d := 24)
    (w := u.needs) (by decide) (by decide) rfl
  let v6 := patchWord v5 (a.physical (low+32)) (u.out)
  obtain ⟨f6,b6⟩ := lowStore e f5 b5 (t := v6) (d := 32)
    (w := u.out) (by decide) (by decide) rfl
  let v7 := patchWord v6 (a.physical (low+40)) (MayElicit.RVImage.ringWord u)
  obtain ⟨f7,b7⟩ := lowStore e f6 b6 (t := v7) (d := 40)
    (w := MayElicit.RVImage.ringWord u) (by decide) (by decide) rfl
  have eq : MayElicit.RVImage.afterRing (gateArgs a s) = v7 := by
    have base : MayElicit.RVImage.stack (gateArgs a s) = low := Geometry.lowStack
    unfold MayElicit.RVImage.afterRing MayElicit.RVImage.saved MayElicit.RVImage.dest
    simp only [base,List.foldl_cons,List.foldl_nil,v7,v6,v5,v4,v3,v2,v1,u]
    rfl
  dsimp only
  rw [eq]
  exact ⟨f7,b7⟩

end Quic.StreamFrame.RISCV64
