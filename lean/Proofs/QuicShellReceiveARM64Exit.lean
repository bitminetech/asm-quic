import Proofs.QuicShellReceiveARM64Capacity
import Proofs.QuicShellReceiveJournal

namespace Quic.ShellUDP.Receive.ARM64.ReceiveProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {env : ShellReceive.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellReceive (Input Datagram)
variable {w : Input} {past : Prefix} {off : Nat} {fd : Word}

open Quic.ShellReceive (attempts growth)

theorem exit_linux {l : Load .linuxArm} (e : Loaded .receive .linux l p s)
    (h : LoopState .linux p s w past i off 212 u)
    (all : attempts p.extent w env = past) (pos : off = w.offset+w.used+growth past) :
    Executes (engine .linux p env) p.ret u [] (finishPlan p .linuxArm)
      ((model .linux).Post p s w env) := by
  let t1 := opd2800000 u
  have pc0 : u.pc = plus p.entry 212 := h.pc
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 0) 0 0) = ⟨plus p.entry 212,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 216 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .receive .linuxArm p 212 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨53,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 0) 0 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd2800000_eq _ u]
    exact .nil _
  have stable : Stable .linux p s t1 := ⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩
  obtain ⟨v,tail,back,abi,code,mem⟩ := finish_linux (env := env) e stable loc
  have same : (model .linux).reader v = (model .linux).reader u :=
    congrArg (fun bytes => (model .linux).reader {u with mem := bytes}) mem
  have status : (model .linux).status v = some 0 := congrArg some code
  apply (run.append tail).thenRun (ys := [])
  refine .done (congrArg some back) ⟨abi,?_,?_⟩
  · intro x away
    change v.mem.read8 x = _
    rw [mem]
    exact h.broad.outside x (fun hit => away (hit.elim
      (fun a => .inl (.inl a)) (fun a => .inr ⟨rfl,a⟩)))
  exact Journal.output (model := model .linux) (s := s) (u := v) (by rw [same];exact h.log)
    status all pos

theorem room_linux {l : Load .linuxArm} (e : Loaded .receive .linux l p s)
    (input : Inputs (platform .linuxArm) ((model .linux).reader s) p w)
    {outer : Bool} (h : Cursor .linux p s w past i off outer u)
    (hit : w.sockets[i]? = some fd) (fit : off+2112 ≤ p.extent) :
    ∃ t, Segment (engine .linux p env) p.ret u (enter .linuxArm p i w.sockets.length outer) t ∧
      Space .linux p s w past i off fd t := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
  cases outer with
  | false =>
    exact space_linux e ⟨h.toLoopState,h.selected rfl fd hit⟩ fit
  | true =>
    obtain ⟨v,test,a⟩ := liveTest_linux (env := env) e input h.toLoopState lt
    obtain ⟨z,sel,b⟩ := select_linux (env := env) e input a hit
    obtain ⟨t,room,k⟩ := space_linux (env := env) e b fit
    simp only [enter,lt,↓reduceIte]
    exact ⟨t,test.append (sel.append room),k⟩

theorem stop_linux {l : Load .linuxArm} (e : Loaded .receive .linux l p s)
    (input : Inputs (platform .linuxArm) ((model .linux).reader s) p w)
    {outer : Bool} (h : Cursor .linux p s w past i off outer u)
    (all : attempts p.extent w env = past) (pos : off = w.offset+w.used+growth past)
    (stop : (outer = true ∧ i = w.sockets.length) ∨
      (i < w.sockets.length ∧ ¬ off+2112 ≤ p.extent)) :
    Executes (engine .linux p env) p.ret u [] (enter .linuxArm p i w.sockets.length outer ++ finishPlan p .linuxArm)
      ((model .linux).Post p s w env) := by
  rcases stop with ⟨rfl,eq⟩ | ⟨lt,fit⟩
  · obtain ⟨v,test,a⟩ := endTest_linux (env := env) e input h.toLoopState eq
    have notlt : ¬ i < w.sockets.length := by omega
    simp only [enter,notlt,↓reduceIte,List.append_nil]
    exact test.thenRun (exit_linux e a all pos)
  have hit := List.getElem?_eq_getElem lt
  cases outer with
  | false =>
    have picked : Selected .linux p s w past i off w.sockets[i] u :=
      ⟨h.toLoopState,h.selected rfl _ hit⟩
    obtain ⟨v,run,a⟩ := full_linux (env := env) e picked fit
    exact run.thenRun (exit_linux e a all pos)
  | true =>
    obtain ⟨v,test,a⟩ := liveTest_linux (env := env) e input h.toLoopState lt
    obtain ⟨z,sel,b⟩ := select_linux (env := env) e input a hit
    obtain ⟨t,room,k⟩ := full_linux (env := env) e b fit
    simp only [enter,lt,↓reduceIte]
    exact (test.append (sel.append room)).thenRun (exit_linux e k all pos)

theorem exit_macos {l : Load .macosArm} (e : Loaded .receive .macos l p s)
    (h : LoopState .macos p s w past i off 204 u)
    (all : attempts p.extent w env = past) (pos : off = w.offset+w.used+growth past) :
    Executes (engine .macos p env) p.ret u [] (finishPlan p .macosArm)
      ((model .macos).Post p s w env) := by
  let t1 := opd2800000 u
  have pc0 : u.pc = plus p.entry 204 := h.pc
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 0) 0 0) = ⟨plus p.entry 204,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 208 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .receive .macosArm p 204 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨51,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 0) 0 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd2800000_eq _ u]
    exact .nil _
  have stable : Stable .macos p s t1 := ⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩
  obtain ⟨v,tail,back,abi,code,mem⟩ := finish_macos (env := env) e stable loc
  have same : (model .macos).reader v = (model .macos).reader u :=
    congrArg (fun bytes => (model .macos).reader {u with mem := bytes}) mem
  have status : (model .macos).status v = some 0 := congrArg some code
  apply (run.append tail).thenRun (ys := [])
  refine .done (congrArg some back) ⟨abi,?_,?_⟩
  · intro x away
    change v.mem.read8 x = _
    rw [mem]
    exact h.broad.outside x (fun hit => away (hit.elim
      (fun a => .inl (.inl a)) (fun a => .inr ⟨rfl,a⟩)))
  exact Journal.output (model := model .macos) (s := s) (u := v) (by rw [same];exact h.log)
    status all pos

theorem room_macos {l : Load .macosArm} (e : Loaded .receive .macos l p s)
    (input : Inputs (platform .macosArm) ((model .macos).reader s) p w)
    {outer : Bool} (h : Cursor .macos p s w past i off outer u)
    (hit : w.sockets[i]? = some fd) (fit : off+2112 ≤ p.extent) :
    ∃ t, Segment (engine .macos p env) p.ret u (enter .macosArm p i w.sockets.length outer) t ∧
      Space .macos p s w past i off fd t := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
  cases outer with
  | false =>
    exact space_macos e ⟨h.toLoopState,h.selected rfl fd hit⟩ fit
  | true =>
    obtain ⟨v,test,a⟩ := liveTest_macos (env := env) e input h.toLoopState lt
    obtain ⟨z,sel,b⟩ := select_macos (env := env) e input a hit
    obtain ⟨t,room,k⟩ := space_macos (env := env) e b fit
    simp only [enter,lt,↓reduceIte]
    exact ⟨t,test.append (sel.append room),k⟩

theorem stop_macos {l : Load .macosArm} (e : Loaded .receive .macos l p s)
    (input : Inputs (platform .macosArm) ((model .macos).reader s) p w)
    {outer : Bool} (h : Cursor .macos p s w past i off outer u)
    (all : attempts p.extent w env = past) (pos : off = w.offset+w.used+growth past)
    (stop : (outer = true ∧ i = w.sockets.length) ∨
      (i < w.sockets.length ∧ ¬ off+2112 ≤ p.extent)) :
    Executes (engine .macos p env) p.ret u [] (enter .macosArm p i w.sockets.length outer ++ finishPlan p .macosArm)
      ((model .macos).Post p s w env) := by
  rcases stop with ⟨rfl,eq⟩ | ⟨lt,fit⟩
  · obtain ⟨v,test,a⟩ := endTest_macos (env := env) e input h.toLoopState eq
    have notlt : ¬ i < w.sockets.length := by omega
    simp only [enter,notlt,↓reduceIte,List.append_nil]
    exact test.thenRun (exit_macos e a all pos)
  have hit := List.getElem?_eq_getElem lt
  cases outer with
  | false =>
    have picked : Selected .macos p s w past i off w.sockets[i] u :=
      ⟨h.toLoopState,h.selected rfl _ hit⟩
    obtain ⟨v,run,a⟩ := full_macos (env := env) e picked fit
    exact run.thenRun (exit_macos e a all pos)
  | true =>
    obtain ⟨v,test,a⟩ := liveTest_macos (env := env) e input h.toLoopState lt
    obtain ⟨z,sel,b⟩ := select_macos (env := env) e input a hit
    obtain ⟨t,room,k⟩ := full_macos (env := env) e b fit
    simp only [enter,lt,↓reduceIte]
    exact (test.append (sel.append room)).thenRun (exit_macos e k all pos)

theorem exit_windows {l : Load .windowsArm} (e : Loaded .receive .windows l p s)
    (h : LoopState .windows p s w past i off 212 u)
    (all : attempts p.extent w env = past) (pos : off = w.offset+w.used+growth past) :
    Executes (engine .windows p env) p.ret u [] (finishPlan p .windowsArm)
      ((model .windows).Post p s w env) := by
  let t1 := opd2800000 u
  have pc0 : u.pc = plus p.entry 212 := h.pc
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 0) 0 0) = ⟨plus p.entry 212,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 216 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .receive .windowsArm p 212 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨53,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 0) 0 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd2800000_eq _ u]
    exact .nil _
  have stable : Stable .windows p s t1 := ⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩
  obtain ⟨v,tail,back,abi,code,mem⟩ := finish_windows (env := env) e stable loc
  have same : (model .windows).reader v = (model .windows).reader u :=
    congrArg (fun bytes => (model .windows).reader {u with mem := bytes}) mem
  have status : (model .windows).status v = some 0 := congrArg some code
  apply (run.append tail).thenRun (ys := [])
  refine .done (congrArg some back) ⟨abi,?_,?_⟩
  · intro x away
    change v.mem.read8 x = _
    rw [mem]
    exact h.broad.outside x (fun hit => away (hit.elim
      (fun a => .inl (.inl a)) (fun a => .inr ⟨rfl,a⟩)))
  exact Journal.output (model := model .windows) (s := s) (u := v) (by rw [same];exact h.log)
    status all pos

theorem room_windows {l : Load .windowsArm} (e : Loaded .receive .windows l p s)
    (input : Inputs (platform .windowsArm) ((model .windows).reader s) p w)
    {outer : Bool} (h : Cursor .windows p s w past i off outer u)
    (hit : w.sockets[i]? = some fd) (fit : off+2112 ≤ p.extent) :
    ∃ t, Segment (engine .windows p env) p.ret u (enter .windowsArm p i w.sockets.length outer) t ∧
      Space .windows p s w past i off fd t := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
  cases outer with
  | false =>
    exact space_windows e ⟨h.toLoopState,h.selected rfl fd hit⟩ fit
  | true =>
    obtain ⟨v,test,a⟩ := liveTest_windows (env := env) e input h.toLoopState lt
    obtain ⟨z,sel,b⟩ := select_windows (env := env) e input a hit
    obtain ⟨t,room,k⟩ := space_windows (env := env) e b fit
    simp only [enter,lt,↓reduceIte]
    exact ⟨t,test.append (sel.append room),k⟩

theorem stop_windows {l : Load .windowsArm} (e : Loaded .receive .windows l p s)
    (input : Inputs (platform .windowsArm) ((model .windows).reader s) p w)
    {outer : Bool} (h : Cursor .windows p s w past i off outer u)
    (all : attempts p.extent w env = past) (pos : off = w.offset+w.used+growth past)
    (stop : (outer = true ∧ i = w.sockets.length) ∨
      (i < w.sockets.length ∧ ¬ off+2112 ≤ p.extent)) :
    Executes (engine .windows p env) p.ret u [] (enter .windowsArm p i w.sockets.length outer ++ finishPlan p .windowsArm)
      ((model .windows).Post p s w env) := by
  rcases stop with ⟨rfl,eq⟩ | ⟨lt,fit⟩
  · obtain ⟨v,test,a⟩ := endTest_windows (env := env) e input h.toLoopState eq
    have notlt : ¬ i < w.sockets.length := by omega
    simp only [enter,notlt,↓reduceIte,List.append_nil]
    exact test.thenRun (exit_windows e a all pos)
  have hit := List.getElem?_eq_getElem lt
  cases outer with
  | false =>
    have picked : Selected .windows p s w past i off w.sockets[i] u :=
      ⟨h.toLoopState,h.selected rfl _ hit⟩
    obtain ⟨v,run,a⟩ := full_windows (env := env) e picked fit
    exact run.thenRun (exit_windows e a all pos)
  | true =>
    obtain ⟨v,test,a⟩ := liveTest_windows (env := env) e input h.toLoopState lt
    obtain ⟨z,sel,b⟩ := select_windows (env := env) e input a hit
    obtain ⟨t,room,k⟩ := full_windows (env := env) e b fit
    simp only [enter,lt,↓reduceIte]
    exact (test.append (sel.append room)).thenRun (exit_windows e k all pos)

end Quic.ShellUDP.Receive.ARM64.ReceiveProof
