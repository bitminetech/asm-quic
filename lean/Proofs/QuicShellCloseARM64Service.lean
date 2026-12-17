import Expected.QuicShellCloseARM64
import Proofs.QuicShellCloseARM64Decode
import Proofs.QuicShellClosePlan

namespace Quic.ShellClose.ARM64
open Quic.Baseline
open Quic.HeapFree.Registered (inside Event)
open Arm64

variable {os : OS} {p : Key} {s t : State}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

theorem platform_profile (os : OS) : platform (profile os) = os := by cases os <;> rfl

theorem possible (s : State) (v : Word) : ∃ t, Reply os p s v t := by
  refine ⟨{s with regs := s.regs.write 0 v, status := .Running, pc := if os = .linux then s.pc+4 else reg s 30},
    rfl,rfl,rfl,⟨?_,fun _ _ _ => rfl,rfl⟩,?_,fun _ _ => rfl,rfl,fun _ _ h => h⟩
  · intro j h _
    have n : j ≠ 0#5 := by intro he; subst j; contradiction
    simp [reg,RegFile.write,RegFile.read,n]
  · simp [reg,RegFile.write,RegFile.read]

theorem alignedFrame (g : Geometry (profile os) p) :
    (p.frame (profile os)).toNat % 16 = 0 := by
  rw [g.frame_nat]
  have x := g.align
  have y := g.low
  cases os <;> simp only [profile,frameSize,Put24.Contract.Profile.stack] at * <;> omega

theorem outside {v} (r : Reply os p s v t) (x : Address)
    (h : ¬ (p.stack (profile os)).Contains x) : t.mem.read8 x = s.mem.read8 x :=
  r.outside x fun bad => h bad.2.1

theorem invoke {ev q xs} {post : List Word → State → Prop}
    (localPC : s.pc ≠ p.ret)
    (run : advance (profile os) p s = some (.native ev q))
    (ready : Ready os p s q)
    (next : ∀ v, Allowed os v → ∀ t, Reply os p s v t →
      Executes os (engine os p) p.ret t xs (fun vs z => post (v::vs) z)) :
    Executes os (engine os p) p.ret s (.native ev q :: xs) post :=
  .invoke (fun eq => localPC (Option.some.inj eq)) run ready
    (fun v _ => possible s v) next

theorem closeGate (foreign : os ≠ .linux) (live : s.status = .Running)
    (pc : s.pc = p.closeAPI) :
    advance (profile os) p s = some (.native none (.close (reg s 0))) := by
  simp [advance,live,platform_profile,foreign,pc]

theorem cleanupGate (live : s.status = .Running) (distinct : p.cleanupAPI ≠ p.closeAPI)
    (pc : s.pc = p.cleanupAPI) :
    advance (profile .windows) p s = some (.native none .cleanup) := by
  simp [advance,live,platform_profile,pc,distinct]

theorem syscallGate (live : s.status = .Running)
    (fetch : (prog .linuxArm p).fetchMem s.mem s.pc = some (.system false 0))
    (nr : reg s 8#5 = 57#64) :
    advance (profile .linux) p s = some (.native (some ⟨s.pc,4,[]⟩) (.close (reg s 0))) := by
  simp [advance,live,profile,platform,fetch,observe]
  rw [nr]
  rfl

end Quic.ShellClose.ARM64
