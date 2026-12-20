import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesX86GateImage
import Proofs.QuicAppFramesX86CertifyGate

namespace Quic.AppFrames.X86_64
variable {ctx : Registered.GateContext}
open X86
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 1000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {t : Cpu} {slots : List (Nat × Address)}

theorem lowStore {m : Bytes} (e : Loaded l a) (f : Framed a s)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    {d : Nat} (fit : d+8 ≤ 64) {w : Address}
    (store : t.mem = s.mem.writeSize .q (gateBase os.profile a.b + BitVec.ofNat 64 d) w) :
    Framed a t ∧ Installed os.profile a.b m (bytes t.mem) slots := by
  have g := e.geometry
  obtain ⟨f',mem⟩ := store_at e f (g.lowWrite fit) store
  exact ⟨f',bank.below (g.lowSlot fit) (g.lowBefore fit) mem⟩

theorem gateStores (e : Loaded l a) (h : LiveGate a s ctx) :
    let u := {s with mem := MayElicit.X86Frame.afterRing s}
    Framed a u ∧ Installed os.profile a.b ctx.before (bytes u.mem)
      ((48,ctx.c.need.toBitVec)::gateSlots a ctx.c) := by
  let ringValue := (Quic.RingFree.available (MayElicit.X86Frame.entryInput s).sentCount
    (MayElicit.X86Frame.entryInput s).sentCapacity).toBitVec
  let low := gateBase os.profile a.b
  let v1 := {s with mem := s.mem.writeSize .q (low+8) (s.regs.rdi)}
  obtain ⟨f1,b1⟩ := lowStore e h.frame h.bank (t := v1) (d := 8)
    (w := s.regs.rdi) (by decide) rfl
  let v2 := {s with mem := v1.mem.writeSize .q (low+16) (s.regs.rsi)}
  obtain ⟨f2,b2⟩ := lowStore e f1 b1 (t := v2) (d := 16)
    (w := s.regs.rsi) (by decide) rfl
  let v3 := {s with mem := v2.mem.writeSize .q (low+24) (s.regs.rdx)}
  obtain ⟨f3,b3⟩ := lowStore e f2 b2 (t := v3) (d := 24)
    (w := s.regs.rdx) (by decide) rfl
  let v4 := {s with mem := v3.mem.writeSize .q (low+32) (s.regs.rcx)}
  obtain ⟨f4,b4⟩ := lowStore e f3 b3 (t := v4) (d := 32)
    (w := s.regs.rcx) (by decide) rfl
  let v5 := {s with mem := v4.mem.writeSize .q (low+40) (s.regs.r8)}
  obtain ⟨f5,b5⟩ := lowStore e f4 b4 (t := v5) (d := 40)
    (w := s.regs.r8) (by decide) rfl
  let v6 := {s with mem := v5.mem.writeSize .q (low+0) (s.rip + 38)}
  obtain ⟨f6,b6⟩ := lowStore e f5 b5 (t := v6) (d := 0)
    (w := s.rip + 38) (by decide) rfl
  let v7 := {s with mem := v6.mem.writeSize .q (low+48) (ringValue)}
  obtain ⟨f7,b7⟩ := lowStore e f6 b6 (t := v7) (d := 48)
    (w := ringValue) (by decide) rfl
  have eq : MayElicit.X86Frame.afterRing s = v7.mem := by
    have frame : MayElicit.X86Frame.frame s = low+8 := by
      change s.regs.rsp-56 = gateBase os.profile a.b+8
      rw [← gateStackBase h,MayElicit.X86Frame.link]; bv_omega
    have link : s.regs.rsp - 64 = low := gateStackBase h
    unfold MayElicit.X86Frame.afterRing MayElicit.X86Frame.expectedMem MayElicit.X86Frame.spilled
    rw [gateSlot h,frame,link]
    simp only [BitVec.add_assoc]
    simp only [v7,v6,v5,v4,v3,v2,v1,low,
      show gateBase os.profile a.b + 0 = gateBase os.profile a.b by simp,
      List.foldl_cons,List.foldl_nil]
    rfl
  dsimp only
  rw [eq]
  exact ⟨f7,b7⟩

end Quic.AppFrames.X86_64
