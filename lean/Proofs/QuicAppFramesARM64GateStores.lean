import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesARM64GateImage
import Proofs.QuicAppFramesARM64CertifyGate

namespace Quic.AppFrames.ARM64
variable {ctx : Registered.GateContext}
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 1000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {t : Arm64.State} {slots : List (Nat × Address)}

theorem lowStore {m : Bytes} (e : Loaded l a) (f : Framed a s)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    {d : Nat} (fit : d+8 ≤ 64) {w : Address}
    (store : t.mem = s.mem.write64 (gateBase os.profile a.b + BitVec.ofNat 64 d) w) :
    Framed a t ∧ Installed os.profile a.b m (bytes t.mem) slots := by
  have g := e.geometry
  obtain ⟨f',mem⟩ := store_at e f (g.lowWrite fit) store
  exact ⟨f',bank.below (g.lowSlot fit) (g.lowBefore fit) mem⟩

theorem gateStores (e : Loaded l a) (h : LiveGate a s ctx) :
    let u := {s with mem := MayElicit.ARM64Frame.afterRing s}
    Framed a u ∧ Installed os.profile a.b ctx.before (bytes u.mem)
      ((48,ctx.c.need.toBitVec)::controlSlots a) := by
  let ringValue := (Quic.RingFree.available (MayElicit.ARM64Frame.entryInput s).sentCount
    (MayElicit.ARM64Frame.entryInput s).sentCapacity).toBitVec
  let low := gateBase os.profile a.b
  let v1 := {s with mem := s.mem.write64 (low+0) (reg s 29)}
  obtain ⟨f1,b1⟩ := lowStore e h.frame h.bank (t := v1) (d := 0)
    (w := reg s 29) (by decide) rfl
  let v2 := {s with mem := v1.mem.write64 (low+8) (reg s 30)}
  obtain ⟨f2,b2⟩ := lowStore e f1 b1 (t := v2) (d := 8)
    (w := reg s 30) (by decide) rfl
  let v3 := {s with mem := v2.mem.write64 (low+16) (reg s 0)}
  obtain ⟨f3,b3⟩ := lowStore e f2 b2 (t := v3) (d := 16)
    (w := reg s 0) (by decide) rfl
  let v4 := {s with mem := v3.mem.write64 (low+24) (reg s 1)}
  obtain ⟨f4,b4⟩ := lowStore e f3 b3 (t := v4) (d := 24)
    (w := reg s 1) (by decide) rfl
  let v5 := {s with mem := v4.mem.write64 (low+32) (reg s 2)}
  obtain ⟨f5,b5⟩ := lowStore e f4 b4 (t := v5) (d := 32)
    (w := reg s 2) (by decide) rfl
  let v6 := {s with mem := v5.mem.write64 (low+40) (reg s 3)}
  obtain ⟨f6,b6⟩ := lowStore e f5 b5 (t := v6) (d := 40)
    (w := reg s 3) (by decide) rfl
  let v7 := {s with mem := v6.mem.write64 (low+48) (reg s 4)}
  obtain ⟨f7,b7⟩ := lowStore e f6 b6 (t := v7) (d := 48)
    (w := reg s 4) (by decide) rfl
  let v8 := {s with mem := v7.mem.write64 (low+56) (ringValue)}
  obtain ⟨f8,b8⟩ := lowStore e f7 b7 (t := v8) (d := 56)
    (w := ringValue) (by decide) rfl
  have eq : MayElicit.ARM64Frame.afterRing s = v8.mem := by
    unfold MayElicit.ARM64Frame.afterRing MayElicit.ARM64Frame.memAt MayElicit.ARM64Frame.spills
    rw [gateStackBase h]
    simp only [v8,v7,v6,v5,v4,v3,v2,v1,low,
      show gateBase os.profile a.b + 0 = gateBase os.profile a.b by simp,
      List.foldl_cons,List.foldl_nil,List.take_succ_cons,List.take_zero]
    rfl
  dsimp only
  rw [eq]
  exact ⟨f8,b8⟩

end Quic.AppFrames.ARM64
