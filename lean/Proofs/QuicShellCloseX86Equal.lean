import Proofs.QuicShellCloseX86Advance

namespace Quic.ShellClose.X86_64
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000
set_option linter.unusedSimpArgs false

theorem total_linux : (model .linux).Total := by
  apply Model.Loop.total rfl
  intro l p s w entry
  have e : Loaded .linux l p s := entry.loaded
  have size := entry.permitted.1
  have count : s.mem.readSize .q (p.ctx+8) = BitVec.ofNat 64 w.sockets.length :=
    Option.some.inj entry.count
  refine ⟨e.geometry,LoopState .linux p s w.sockets.length,
    ⟨finish_linux e w size,setup_linux e size count,?_⟩⟩
  intro i left u fd length state input valid ys post next
  have hi : i < w.sockets.length := by omega
  have small : i < 4 := by omega
  obtain ⟨a,pre,call⟩ := prepare_linux e state.active state.pc small (Option.some.inj input) valid
  let tail : List Action := [cpu .linuxX86 p i 38 4 (.slot .write 8 8),
    cpu .linuxX86 p i 42 4 .none,
    cpu .linuxX86 p i 46 2 .none,
    cpu .linuxX86 p i 48 2 .none]
  refine pre.thenRun (invoke (post := post) (xs := tail ++ ys) call.localPC call.gate call.ready ?_)
  intro v ok r reply
  obtain ⟨active,fr,start⟩ := resumeCall e.geometry state.active call reply
  obtain ⟨b,store,activeB,memB,pcB,out⟩ := store_linux e active hi small start reply.result
  obtain ⟨z,advance,loop,same⟩ := advance_linux e activeB (by omega) pcB
  have localMem : Local .linux p i u.mem z.mem := by
    rw [same]
    exact MemoryFrame.trans (fromStack fr) memB
  have keep := wordsKeep (s := u) (t := z) e.geometry (Nat.le_of_lt small) localMem
  have report : (model .linux).Report p i ⟨v,0⟩ z := by
    apply linuxReport _ _ _ _ ok
    rw [same];exact out
  exact (store.append advance).thenRun (next z _ loop keep report)

theorem linux_equal : LinuxExpected := total_linux.equal

#print axioms linux_equal

theorem total_macos : (model .macos).Total := by
  apply Model.Loop.total rfl
  intro l p s w entry
  have e : Loaded .macos l p s := entry.loaded
  have size := entry.permitted.1
  have count : s.mem.readSize .q (p.ctx+8) = BitVec.ofNat 64 w.sockets.length :=
    Option.some.inj entry.count
  refine ⟨e.geometry,LoopState .macos p s w.sockets.length,
    ⟨finish_macos e w size,setup_macos e size count,?_⟩⟩
  intro i left u fd length state input valid ys post next
  have hi : i < w.sockets.length := by omega
  have small : i < 4 := by omega
  obtain ⟨a,pre,call⟩ := prepare_macos e state.active state.pc small (Option.some.inj input) valid
  let tail : List Action := [cpu .macosX86 p i 36 3 (.slot .write 8 4),
    cpu .macosX86 p i 39 4 .none,
    cpu .macosX86 p i 43 2 .none,
    cpu .macosX86 p i 45 2 .none]
  refine pre.thenRun (invoke (post := post) (xs := tail ++ ys) call.localPC call.gate call.ready ?_)
  intro v ok r reply
  obtain ⟨active,fr,start⟩ := resumeCall e.geometry state.active call reply
  obtain ⟨b,store,activeB,memB,pcB,out⟩ := store_macos e active hi small start reply.result
  obtain ⟨z,advance,loop,same⟩ := advance_macos e activeB (by omega) pcB
  have localMem : Local .macos p i u.mem z.mem := by
    rw [same]
    exact MemoryFrame.trans (fromStack fr) memB
  have keep := wordsKeep (s := u) (t := z) e.geometry (Nat.le_of_lt small) localMem
  have report : (model .macos).Report p i ⟨v,0⟩ z := by
    apply macosReport _ _ _ _ ok
    rw [same];exact out
  exact (store.append advance).thenRun (next z _ loop keep report)

theorem macos_equal : MacosExpected := total_macos.equal

#print axioms macos_equal

theorem total_windows : (model .windows).Total := by
  apply Model.Loop.total rfl
  intro l p s w entry
  have e : Loaded .windows l p s := entry.loaded
  have size := entry.permitted.1
  have count : s.mem.readSize .q (p.ctx+8) = BitVec.ofNat 64 w.sockets.length :=
    Option.some.inj entry.count
  refine ⟨e.geometry,LoopState .windows p s w.sockets.length,
    ⟨finish_windows e w size,setup_windows e size count,?_⟩⟩
  intro i left u fd length state input valid ys post next
  have hi : i < w.sockets.length := by omega
  have small : i < 4 := by omega
  obtain ⟨a,pre,call⟩ := prepare_windows e state.active state.pc small (Option.some.inj input) valid
  let tail : List Action := [cpu .windowsX86 p i 36 3 (.slot .write 8 4),
    cpu .windowsX86 p i 39 5 .pushReturn,
    bridge p ((image .windowsX86).imports[1]!) 0 6 true,
    .native none .cleanup,
    cpu .windowsX86 p i 44 3 (.slot .write 12 4),
    cpu .windowsX86 p i 47 4 .none,
    cpu .windowsX86 p i 51 2 .none,
    cpu .windowsX86 p i 53 2 .none]
  refine pre.thenRun (invoke (post := post) (xs := tail ++ ys) call.localPC call.gate call.ready ?_)
  intro v ok r reply
  obtain ⟨active,fr,start⟩ := resumeCall e.geometry state.active call reply
  obtain ⟨b,store,activeB,memB,pcB,out⟩ := store_windows e active hi small start reply.result
  obtain ⟨c,bridgeCall,cleanup⟩ := prepare_windows_cleanup e activeB pcB
  let rest : List Action := [cpu .windowsX86 p i 44 3 (.slot .write 12 4),
    cpu .windowsX86 p i 47 4 .none,
    cpu .windowsX86 p i 51 2 .none,
    cpu .windowsX86 p i 53 2 .none]
  refine (store.append bridgeCall).thenRun (invoke (post := fun vs z => post (v::vs) z)
    (xs := rest ++ ys) cleanup.localPC cleanup.gate cleanup.ready ?_)
  intro code ok' d rep
  obtain ⟨activeD,frD,startD⟩ := resumeCall e.geometry activeB cleanup rep
  obtain ⟨f,write,act,memF,pcF,high,low⟩ := store_windows_cleanup e activeD hi small startD rep.result
  have low' := low.trans ((preserveHalf e.geometry small frD).trans out)
  obtain ⟨z,advance,loop,same⟩ := advance_windows e act (by omega) pcF
  have localMem : Local .windows p i u.mem z.mem := by
    rw [same]
    exact MemoryFrame.trans (fromStack fr) (MemoryFrame.trans memB (MemoryFrame.trans (fromStack frD) memF))
  have keep := wordsKeep (s := u) (t := z) e.geometry (Nat.le_of_lt small) localMem
  have report : (model .windows).Report p i ⟨v,code⟩ z := by
    apply windowsReport _ _ _ _ _ ok ok'
    · rw [same];exact low'
    · rw [same];exact high
  exact (write.append advance).thenRun (next z _ loop keep report)

theorem windows_equal : WindowsExpected := total_windows.equal

#print axioms windows_equal


end Quic.ShellClose.X86_64
