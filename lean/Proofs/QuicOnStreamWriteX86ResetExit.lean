import Proofs.QuicOnStreamWriteX86ResetMemory

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {i : ResetInput a s} {es : List Event} {out : Bytes}

theorem reset_exit (e : Loaded load a) (k : ResetReady a s)
    (h : Quic.StreamResetLocal.X86_64.Completed a.calls.reset (resetCall a s i) es t)
    (result : Mirror a.b.extent (view (bytes t.mem) a.b.state) out)
    : Restorable a (placed a.b (original a) out) t ∧
      t.rip = (a.b.entry + 277) := by
  obtain ⟨frame,spill⟩ := reset_memory e k h
  have viewAfter : View a.b (bytes t.mem) (placed a.b (original a) out) := by
    refine View.placed_view e.geometry ?_ result
    intro v hit
    have away : untouched os.profile a.b v :=
      ⟨e.geometry.eventApart (by simp) _ hit,fun bad =>
        e.geometry.eventApart (by simp) _ hit (Within.sub
          (Within.stack (b := a.b) (p := os.profile) (r := a.b.scratch os.profile) ⟨Nat.le_refl _,Nat.le_refl _⟩) bad)⟩
    exact frame.outside v away
  have ret : (a.b.resetBuffers os.profile).ret = StreamDrop.Registered.continuation a.calls.reset :=
    (return_sites e.link e.located e.incoming.1).2.2.1
  have g := e.geometry
  refine ⟨?_,?_⟩
  · obtain ⟨_,sp,live,regs,amb⟩ := h.abi
    refine ⟨frame,viewAfter,spill,live,amb.trans k.ambient,
      ⟨(regs .r14 (by simp [HeapFree.X86_64.preserved])).trans k.reserved.1,
        (regs .r15 (by simp [HeapFree.X86_64.preserved])).trans k.reserved.2⟩,?_⟩
    change t.regs.rsp = s.regs.rsp + 8 at sp
    rw [sp,k.sp]; bv_omega
  · have pc := h.path.2
    rw [← ret] at pc
    cases os <;> exact pc

end Quic.OnStreamWrite.X86_64
