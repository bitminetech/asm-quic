import Proofs.QuicShellWaitARM64Count



namespace Quic.ShellTime.ARM64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

open Quic.ShellWait (Resources)
variable {w : Resources}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellWait (delay)

theorem duration_linux {l : Load .linuxArm} (e : Loaded .wait .linux l p s)
    (input : Wait.Inputs (model .linux) p s w) (sample : Monotonic .linux) (now : Word)
    (time : FirstLinux p s w sample u) (value : sample.read = some now) :
    ∃ t, Segment (engine .linux p) p.ret u (Wait.durationPath .linuxArm p w.deadline now) t ∧
      Loop .linux p s w (delay w.deadline now) 0 132 t := by
  obtain ⟨a,read,f,loc,d,k,current⟩ := readLinux e sample now time value
  obtain ⟨b,sub,g,pos,diff,d1,k1⟩ := remaining_linux e f loc now current
  obtain ⟨x,cap,j,pc,us,d2,k2⟩ := clamp_linux e g pos now diff
  obtain ⟨v,conv,h,next,ready⟩ := convert_linux e j pc _ (Nat.min_le_left _ _) us (d2.trans (d1.trans d)) (k2.trans (k1.trans k))
  obtain ⟨t,last,loop⟩ := count_linux e input h next (delay w.deadline now) ready
  have all := read.append (sub.append (cap.append (conv.append last)))
  refine ⟨t,?_,loop⟩
  simpa only [Wait.durationPath,List.append_assoc] using all

theorem duration_macos {l : Load .macosArm} (e : Loaded .wait .macos l p s)
    (input : Wait.Inputs (model .macos) p s w) (sample : Monotonic .macos) (now : Word)
    (time : FirstMac p s w sample u) (value : sample.read = some now) :
    ∃ t, Segment (engine .macos p) p.ret u (Wait.durationPath .macosArm p w.deadline now) t ∧
      Loop .macos p s w (delay w.deadline now) 0 96 t := by
  obtain ⟨a,read,f,loc,current,k⟩ := readMac e sample now time value
  obtain ⟨b,sub,g,pos,diff,d1,k1⟩ := remaining_macos e f loc now current
  obtain ⟨x,cap,j,pc,us,d2,k2⟩ := clamp_macos e g pos now diff
  obtain ⟨v,conv,h,next,ready⟩ := convert_macos e j pc _ (Nat.min_le_left _ _) us (k2.trans (k1.trans k))
  obtain ⟨t,last,loop⟩ := count_macos e input h next (delay w.deadline now) ready
  have all := read.append (sub.append (cap.append (conv.append last)))
  refine ⟨t,?_,loop⟩
  simpa only [Wait.durationPath,List.append_assoc] using all

theorem duration_windows {l : Load .windowsArm} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w) (sample : Monotonic .windows) (now : Word)
    (time : Returned p s w (Wait.micros .windows sample.answer.expose) u) (value : sample.read = some now) :
    ∃ t, Segment (engine .windows p) p.ret u (Wait.durationPath .windowsArm p w.deadline now) t ∧
      Loop .windows p s w (delay w.deadline now) 0 92 t := by
  rw [Wait.micros_eq sample value] at time
  obtain ⟨a,read,f,loc,current⟩ := readWin e now time
  obtain ⟨b,sub,g,pos,diff,d1,k1⟩ := remaining_windows e f loc now current
  obtain ⟨x,cap,j,pc,us,d2,k2⟩ := clamp_windows e g pos now diff
  obtain ⟨v,conv,h,next,ready⟩ := convert_windows e j pc _ (Nat.min_le_left _ _) us
  obtain ⟨t,last,loop⟩ := count_windows e input h next (delay w.deadline now) ready
  have all := read.append (sub.append (cap.append (conv.append last)))
  refine ⟨t,?_,loop⟩
  simpa only [Wait.durationPath,List.append_assoc] using all

end Quic.ShellTime.ARM64.WaitProof
