import Expected.QuicShellCloseX86
import Proofs.QuicShellCloseX86Decode
import Proofs.QuicShellClosePlan

namespace Quic.ShellClose.X86_64
open Quic.Baseline
open Quic.HeapFree.Registered (inside Event)
open X86

variable {os : OS} {p : Key} {s t : Cpu}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

theorem platform_profile (os : OS) : platform (profile os) = os := by cases os <;> rfl

theorem possible (s : Cpu) (v : Word) : ∃ t, Reply os p s v t := by
  exact ⟨{s with regs := {s.regs with rax := v, rsp := if os = .linux then s.regs.rsp else s.regs.rsp+8}, rip := if os = .linux then s.rip+2 else s.mem.readSize .q s.regs.rsp, ms := none, flags := {s.flags with df := false}},
    rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    fun _ => ⟨rfl,rfl,fun _ _ => rfl⟩,rfl,fun _ _ => rfl⟩

theorem alignedFrame (g : Geometry (profile os) p) :
    (p.frame (profile os)).toNat % 16 = 0 := by
  rw [g.frame_nat]
  have x := g.align
  have y := g.low
  cases os <;> simp only [profile,frameSize,Put24.Contract.Profile.stack] at * <;> omega

theorem outside {v} (r : Reply os p s v t) (x : Address)
    (h : ¬ (p.stack (profile os)).Contains x) : t.mem.read x = s.mem.read x :=
  r.outside x fun bad => h bad.2.1

theorem invoke {ev q xs} {post : List Word → Cpu → Prop}
    (localPC : s.rip ≠ p.ret)
    (run : advance (profile os) p s = some (.native ev q))
    (ready : Ready os p s q)
    (next : ∀ v, Allowed os v → ∀ t, Reply os p s v t →
      Executes os (engine os p) p.ret t xs (fun vs z => post (v::vs) z)) :
    Executes os (engine os p) p.ret s (.native ev q :: xs) post :=
  .invoke (fun eq => localPC (Option.some.inj eq)) run ready
    (fun v _ => possible s v) next

theorem closeGate (foreign : os ≠ .linux) (live : s.ms = none)
    (pc : s.rip = p.closeAPI) :
    advance (profile os) p s = some (.native none
      (.close (if os = .windows then s.regs.rcx else s.regs.rdi))) := by
  simp [advance,guard,live,platform_profile,foreign,pc]

theorem cleanupGate (live : s.ms = none) (distinct : p.cleanupAPI ≠ p.closeAPI)
    (pc : s.rip = p.cleanupAPI) :
    advance (profile .windows) p s = some (.native none .cleanup) := by
  simp [advance,guard,live,platform_profile,pc,distinct]

theorem syscallGate (live : s.ms = none) (pc : s.rip = plus p.entry 36)
    (instruction : fetch s 2 = some .syscall) (nr : s.regs.rax = 3) :
    advance (profile .linux) p s = some (.native (some ⟨s.rip,2,[]⟩) (.close s.regs.rdi)) := by
  have n : width .linuxX86 (s.rip-p.entry).toNat = 2 := by
    rw [show s.rip-p.entry = 36 by rw [pc]; unfold plus; bv_omega]
    rfl
  have empty : (image .linuxX86).imports = [] := rfl
  simp [advance,guard,live,profile,platform,empty,nr,-BitVec.toNat_sub]
  rw [n,instruction]
  rfl

end Quic.ShellClose.X86_64
