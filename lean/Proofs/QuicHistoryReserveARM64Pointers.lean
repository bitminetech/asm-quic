import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Guard

namespace Quic.HistoryReserve.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}

def pointerEvents (k : Public) :=
  [cpu k 13 (some (.read,k.b.request,8)),
       cpu k 14 none,
       cpu k 15 (some (.read,(Offset (Offset k.b.state k.g.connection) 2192),8)),
       cpu k 16 none,
       cpu k 17 (some (.read,(Offset (Offset k.b.state k.g.connection) 2200),8)),
       cpu k 18 none]

def Pointers (c : Call os) (s : State) :=
  reg s 27 = c.d.b.state ∧
  reg s 19 = BitVec.ofNat 64 c.d.key.g.slots ∧
  reg s 20 = Offset c.d.b.state c.d.key.g.connection ∧
  reg s 9 = Offset c.d.b.state c.d.key.g.sent ∧
  reg s 21 = Offset c.d.b.state c.d.key.g.trailer

private theorem readConnection (h : Invariant c .bounded c.d.a.readByte s) :
    ∃ t, At c c.d.a.readByte 15 t ∧ reg t 27 = c.d.b.state ∧ reg t 19 = BitVec.ofNat 64 c.d.key.g.slots ∧
      reg t 20 = Offset c.d.b.state c.d.key.g.connection ∧
      Route c s [cpu c.d.key 13 (some (.read,c.d.key.b.request,8)),
       cpu c.d.key 14 none] t := by
  obtain ⟨ready,pc,state,slots,req⟩ := h
  have hs : At c c.d.a.readByte 13 s := ⟨ready,pc⟩
  let b := (set s 20 (BitVec.ofNat 64 c.d.key.g.connection)).advancePC
  have p₀ : Route c s [cpu c.d.key 13 (some (.read,c.d.b.request,8))] b := by
    refine tick (i := 13) (op := .ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 1) 0))
      (by decide) hs.2 ready.live ready.permission.caller (by decide +kernel)
      ?_ (.inr (.inl (inputConn c.d))) ?_
    · change Event.caller s.pc (some (.read,reg s 1+0,8)) = _
      rw [hs.2,req,show c.d.b.request + 0 = c.d.b.request by simp];rfl
    · have effect := loadWord c.d.b.entry s 1 20 0 (ready.permission.input _ _
        (by rw [req,show c.d.b.request + 0 = c.d.b.request by simp];exact inputConn c.d))
      rw [req,show c.d.b.request + 0 = c.d.b.request by simp,ready.view.loadConn] at effect
      exact effect
  have hb : At c c.d.a.readByte 14 b := by
    refine ⟨⟨ready.view,ready.permission,ready.frame,ready.live,ready.sp,ready.vectors,ready.platform⟩,?_⟩
    change s.pc+4 = _;rw [hs.2,nextAddress]
  obtain ⟨p₁,h₁⟩ := plusAt 20 27 20 0 hb (by decide) (by decide +kernel)
    (v := Offset c.d.b.state c.d.key.g.connection)
    (by change reg s 27 + (BitVec.ofNat 64 c.d.key.g.connection <<< (0 : Nat)) = _;rw [state];simp [Offset]) rfl
  exact ⟨_,h₁,state,slots,rfl,p₀.cons p₁⟩

theorem pointers (h : Invariant c .bounded c.d.a.readByte s) :
    ∃ t, At c c.d.a.readByte 19 t ∧ Pointers c t ∧ Route c s (pointerEvents c.d.key) t := by
  obtain ⟨z,h₁,state,slots,conn,front⟩ := readConnection h
  have sent := (connSpan c.d).part (w := 8) 2192 (by decide) (by decide)
  have cap := (connSpan c.d).part (w := 8) 2200 (by decide) (by decide)
  obtain ⟨p₂,h₂⟩ := loadWordAt 20 9 2192 h₁ (by decide) (by decide +kernel)
    (by change reg z 20 + 2192 = _;rw [conn];exact offPlus _ _ 2192) sent rfl
  rw [sentField] at p₂ h₂
  obtain ⟨p₃,h₃⟩ := plusAt 9 27 9 0 h₂ (by decide) (by decide +kernel)
    (v := Offset c.d.b.state c.d.key.g.sent)
    (by
      change reg z 27 + (BitVec.ofNat 64 c.d.key.g.sent <<< (0 : Nat)) = _
      rw [state];simp [Offset]) rfl
  obtain ⟨p₄,h₄⟩ := loadWordAt 20 10 2200 h₃ (by decide) (by decide +kernel)
    (by change reg z 20 + 2200 = _;rw [conn];exact offPlus _ _ 2200) cap rfl
  rw [capField] at p₄ h₄
  obtain ⟨p₅,h₅⟩ := plusAt 21 9 10 7 h₄ (by decide) (by decide +kernel)
    (v := Offset c.d.b.state c.d.key.g.trailer)
    (by
      change Offset c.d.b.state c.d.key.g.sent + (BitVec.ofNat 64 c.d.key.g.cap <<< (7 : Nat)) = _
      exact trailerAddr c.d) rfl
  rw [← offPlus c.d.b.state c.d.key.g.connection 2192] at p₂
  rw [← offPlus c.d.b.state c.d.key.g.connection 2200] at p₄
  exact ⟨_,h₅,⟨state,slots,conn,rfl,rfl⟩,Route.append front (p₂.cons (p₃.cons (p₄.cons p₅)))⟩

end Quic.HistoryReserve.ARM64
