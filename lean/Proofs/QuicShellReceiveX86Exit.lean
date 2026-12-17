import Proofs.QuicShellReceiveX86Capacity
import Proofs.QuicShellReceiveJournal

namespace Quic.ShellUDP.Receive.X86_64.ReceiveProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {env : ShellReceive.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellReceive (Input Datagram)
variable {w : Input} {past : Prefix} {off : Nat} {fd : Word}

open Quic.ShellReceive (attempts growth)

theorem exit_linux {l : Load .linuxX86} (e : Loaded .receive .linux l p s)
    (h : LoopState .linux p s w past i off 174 u)
    (all : attempts p.extent w env = past) (pos : off = w.offset+w.used+growth past) :
    Executes (engine .linux p env) p.ret u [] (finishPlan p .linuxX86)
      ((model .linux).Post p s w env) := by
  let t1 := opb800000000 u
  have pc0 : u.rip = plus p.entry 174 := h.pc
  have ev0 : observe u ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ = ⟨plus p.entry 174,5,Operand.data .receive .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 179 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .receive .linuxX86 p 174 5 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 174 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opb800000000_eq u h.live]
    exact .nil _
  have stable : Stable .linux p s t1 := ⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩
  obtain ⟨v,tail,back,abi,code,mem⟩ := finish_linux (env := env) e stable loc
  have same : (model .linux).reader v = (model .linux).reader u :=
    congrArg (fun bytes => (model .linux).reader {u with mem := bytes}) mem
  have status : (model .linux).status v = some 0 := congrArg some code
  apply (run.append tail).thenRun (ys := [])
  refine .done (congrArg some back) ⟨abi,?_,?_⟩
  · intro x away
    change v.mem.read x = _
    rw [mem]
    exact h.broad x (fun hit => away (hit.elim
      (fun a => .inl (.inl a)) (fun a => .inr ⟨rfl,a⟩)))
  exact Journal.output (model := model .linux) (s := s) (u := v) (by rw [same];exact h.log)
    status all pos

theorem room_linux {l : Load .linuxX86} (e : Loaded .receive .linux l p s)
    (input : Inputs (platform .linuxX86) ((model .linux).reader s) p w)
    {outer : Bool} (h : Cursor .linux p s w past i off outer u)
    (hit : w.sockets[i]? = some fd) (fit : off+2112 ≤ p.extent) :
    ∃ t, Segment (engine .linux p env) p.ret u (enter .linuxX86 p i w.sockets.length outer) t ∧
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

theorem stop_linux {l : Load .linuxX86} (e : Loaded .receive .linux l p s)
    (input : Inputs (platform .linuxX86) ((model .linux).reader s) p w)
    {outer : Bool} (h : Cursor .linux p s w past i off outer u)
    (all : attempts p.extent w env = past) (pos : off = w.offset+w.used+growth past)
    (stop : (outer = true ∧ i = w.sockets.length) ∨
      (i < w.sockets.length ∧ ¬ off+2112 ≤ p.extent)) :
    Executes (engine .linux p env) p.ret u [] (enter .linuxX86 p i w.sockets.length outer ++ finishPlan p .linuxX86)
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

theorem exit_macos {l : Load .macosX86} (e : Loaded .receive .macos l p s)
    (h : LoopState .macos p s w past i off 168 u)
    (all : attempts p.extent w env = past) (pos : off = w.offset+w.used+growth past) :
    Executes (engine .macos p env) p.ret u [] (finishPlan p .macosX86)
      ((model .macos).Post p s w env) := by
  let t1 := opb800000000 u
  have pc0 : u.rip = plus p.entry 168 := h.pc
  have ev0 : observe u ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ = ⟨plus p.entry 168,5,Operand.data .receive .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 173 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .receive .macosX86 p 168 5 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 168 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opb800000000_eq u h.live]
    exact .nil _
  have stable : Stable .macos p s t1 := ⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩
  obtain ⟨v,tail,back,abi,code,mem⟩ := finish_macos (env := env) e stable loc
  have same : (model .macos).reader v = (model .macos).reader u :=
    congrArg (fun bytes => (model .macos).reader {u with mem := bytes}) mem
  have status : (model .macos).status v = some 0 := congrArg some code
  apply (run.append tail).thenRun (ys := [])
  refine .done (congrArg some back) ⟨abi,?_,?_⟩
  · intro x away
    change v.mem.read x = _
    rw [mem]
    exact h.broad x (fun hit => away (hit.elim
      (fun a => .inl (.inl a)) (fun a => .inr ⟨rfl,a⟩)))
  exact Journal.output (model := model .macos) (s := s) (u := v) (by rw [same];exact h.log)
    status all pos

theorem room_macos {l : Load .macosX86} (e : Loaded .receive .macos l p s)
    (input : Inputs (platform .macosX86) ((model .macos).reader s) p w)
    {outer : Bool} (h : Cursor .macos p s w past i off outer u)
    (hit : w.sockets[i]? = some fd) (fit : off+2112 ≤ p.extent) :
    ∃ t, Segment (engine .macos p env) p.ret u (enter .macosX86 p i w.sockets.length outer) t ∧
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

theorem stop_macos {l : Load .macosX86} (e : Loaded .receive .macos l p s)
    (input : Inputs (platform .macosX86) ((model .macos).reader s) p w)
    {outer : Bool} (h : Cursor .macos p s w past i off outer u)
    (all : attempts p.extent w env = past) (pos : off = w.offset+w.used+growth past)
    (stop : (outer = true ∧ i = w.sockets.length) ∨
      (i < w.sockets.length ∧ ¬ off+2112 ≤ p.extent)) :
    Executes (engine .macos p env) p.ret u [] (enter .macosX86 p i w.sockets.length outer ++ finishPlan p .macosX86)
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

theorem exit_windows {l : Load .windowsX86} (e : Loaded .receive .windows l p s)
    (h : LoopState .windows p s w past i off 184 u)
    (all : attempts p.extent w env = past) (pos : off = w.offset+w.used+growth past) :
    Executes (engine .windows p env) p.ret u [] (finishPlan p .windowsX86)
      ((model .windows).Post p s w env) := by
  let t1 := opb800000000 u
  have pc0 : u.rip = plus p.entry 184 := h.pc
  have ev0 : observe u ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ = ⟨plus p.entry 184,5,Operand.data .receive .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 189 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .receive .windowsX86 p 184 5 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 184 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opb800000000_eq u h.live]
    exact .nil _
  have stable : Stable .windows p s t1 := ⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩
  obtain ⟨v,tail,back,abi,code,mem⟩ := finish_windows (env := env) e stable loc
  have same : (model .windows).reader v = (model .windows).reader u :=
    congrArg (fun bytes => (model .windows).reader {u with mem := bytes}) mem
  have status : (model .windows).status v = some 0 := congrArg some code
  apply (run.append tail).thenRun (ys := [])
  refine .done (congrArg some back) ⟨abi,?_,?_⟩
  · intro x away
    change v.mem.read x = _
    rw [mem]
    exact h.broad x (fun hit => away (hit.elim
      (fun a => .inl (.inl a)) (fun a => .inr ⟨rfl,a⟩)))
  exact Journal.output (model := model .windows) (s := s) (u := v) (by rw [same];exact h.log)
    status all pos

theorem room_windows {l : Load .windowsX86} (e : Loaded .receive .windows l p s)
    (input : Inputs (platform .windowsX86) ((model .windows).reader s) p w)
    {outer : Bool} (h : Cursor .windows p s w past i off outer u)
    (hit : w.sockets[i]? = some fd) (fit : off+2112 ≤ p.extent) :
    ∃ t, Segment (engine .windows p env) p.ret u (enter .windowsX86 p i w.sockets.length outer) t ∧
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

theorem stop_windows {l : Load .windowsX86} (e : Loaded .receive .windows l p s)
    (input : Inputs (platform .windowsX86) ((model .windows).reader s) p w)
    {outer : Bool} (h : Cursor .windows p s w past i off outer u)
    (all : attempts p.extent w env = past) (pos : off = w.offset+w.used+growth past)
    (stop : (outer = true ∧ i = w.sockets.length) ∨
      (i < w.sockets.length ∧ ¬ off+2112 ≤ p.extent)) :
    Executes (engine .windows p env) p.ret u [] (enter .windowsX86 p i w.sockets.length outer ++ finishPlan p .windowsX86)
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

end Quic.ShellUDP.Receive.X86_64.ReceiveProof
