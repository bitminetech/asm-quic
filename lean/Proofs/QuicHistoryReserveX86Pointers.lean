import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Guard

namespace Quic.HistoryReserve.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

attribute [local irreducible] word readLE

def pointerEvents (k : Public) :=
  [cpu k 43 3 (some (k.b.request,8)) none,
       cpu k 46 3 none none,
       cpu k 49 7 (some ((Offset (Offset k.b.state k.g.connection) 2192),8)) none,
       cpu k 56 3 none none,
       cpu k 59 7 (some ((Offset (Offset k.b.state k.g.connection) 2200),8)) none,
       cpu k 66 4 none none,
       cpu k 70 3 none none]

def Pointers (c : Call os) (s : Cpu) :=
  s.regs.r15 = c.d.b.state ∧
  s.regs.rbx = BitVec.ofNat 64 c.d.key.g.slots ∧
  s.regs.rbp = Offset c.d.b.state c.d.key.g.connection ∧
  s.regs.r8 = Offset c.d.b.state c.d.key.g.sent ∧
  s.regs.r12 = Offset c.d.b.state c.d.key.g.trailer

private theorem readConnection (h : Invariant c .bounded c.d.a.readByte s) :
    ∃ t, At c c.d.a.readByte 49 t ∧ t.regs.r15 = c.d.b.state ∧ t.regs.rbx = BitVec.ofNat 64 c.d.key.g.slots ∧
      t.regs.rbp = Offset c.d.b.state c.d.key.g.connection ∧
      Route c s [cpu c.d.key 43 3 (some (c.d.key.b.request,8)) none,
       cpu c.d.key 46 3 none none] t := by
  obtain ⟨ready,pc,state,slots,req⟩ := h
  have hs : At c c.d.a.readByte 43 s := ⟨ready,pc⟩
  let b := {s with regs := s.regs.set .rbp (BitVec.ofNat 64 c.d.key.g.connection), rip := s.rip+3}
  have p₀ : Route c s [cpu c.d.key 43 3 (some (c.d.b.request,8)) none] b := by
    refine tick (i := 13) (op := loadOp .rbp .rsi 0 3)
      (by decide) hs.2 ready.live ready.code.caller rfl ?_ ?_ ?_
    · simp [observe,loadOp,Ea.addr,Ea.offset,Regs.get,hs.2,req];try rfl
    · exact ⟨fun _ z => by cases z;exact .inr (.inl (inputConn c.d)),fun _ z => by cases z⟩
    · have effect := loadWord s .rbp .rsi 0 3 ready.live
      rw [show s.regs.get .rsi = _ from req,show c.d.b.request + 0 = c.d.b.request by simp,ready.view.loadConn] at effect
      exact effect
  have hb : At c c.d.a.readByte 46 b := by
    refine ⟨⟨ready.view,ready.code,ready.frame,ready.live,ready.sp,ready.ambient⟩,?_⟩
    change s.rip+3 = _;rw [hs.2];exact offPlus _ 43 3
  obtain ⟨p₁,h₁⟩ := plusAt .rbp .r15 hb 14 (by decide) rfl rfl
    (x := Offset c.d.b.state c.d.key.g.connection)
    (by change BitVec.ofNat 64 c.d.key.g.connection + s.regs.r15 = _;rw [state,BitVec.add_comm];rfl) rfl
  exact ⟨_,h₁,state,slots,rfl,p₀.cons p₁⟩

theorem pointers (h : Invariant c .bounded c.d.a.readByte s) :
    ∃ t, At c c.d.a.readByte 73 t ∧ Pointers c t ∧ Route c s (pointerEvents c.d.key) t := by
  obtain ⟨z,h₁,state,slots,conn,front⟩ := readConnection h
  have sent := (connSpan c.d).part (w := 8) 2192 (by decide) (by decide)
  have cap := (connSpan c.d).part (w := 8) 2200 (by decide) (by decide)
  obtain ⟨p₂,h₂⟩ := loadAt .rbp .r8 2192 7 h₁ 15 (by decide) rfl rfl
    (by change z.regs.rbp + 2192 = _;rw [conn];exact offPlus _ _ 2192) sent rfl
  obtain ⟨p₃,h₃⟩ := plusAt .r8 .r15 h₂ 16 (by decide) rfl rfl
    (x := Offset c.d.b.state c.d.key.g.sent)
    (by
      change word c.d.a.readByte (c.d.key.g.connection+2192) + z.regs.r15 = _
      rw [state,sentField,BitVec.add_comm];rfl) rfl
  obtain ⟨p₄,h₄⟩ := loadAt .rbp .r12 2200 7 h₃ 17 (by decide) rfl rfl
    (by change z.regs.rbp + 2200 = _;rw [conn];exact offPlus _ _ 2200) cap rfl
  obtain ⟨p₅,h₅⟩ := scaleAt .r12 h₄ 18 (by decide) rfl rfl rfl
  obtain ⟨p₆,h₆⟩ := plusAt .r12 .r8 h₅ 19 (by decide) rfl rfl
    (x := Offset c.d.b.state c.d.key.g.trailer)
    (by
      change (word c.d.a.readByte (c.d.key.g.connection+2200) <<< (7 : Nat)) + Offset c.d.b.state c.d.key.g.sent = _
      rw [capField,BitVec.add_comm];exact trailerAddr c.d) rfl
  rw [← offPlus c.d.b.state c.d.key.g.connection 2192] at p₂
  rw [← offPlus c.d.b.state c.d.key.g.connection 2200] at p₄
  exact ⟨_,h₆,⟨state,slots,conn,rfl,rfl⟩,Route.append front (p₂.cons (p₃.cons (p₄.cons (p₅.cons p₆))))⟩

end Quic.HistoryReserve.X86_64
