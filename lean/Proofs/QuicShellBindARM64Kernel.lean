import Proofs.QuicShellBindARM64Reply

namespace Quic.ShellUDP.Bind.ARM64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {env : ShellBind.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellBind (Input Replies)
variable {w : Input} {off : Nat} {fd : Word}


open Quic.ShellBind (Report)
variable {r : Report} {d : Option Word} {loc : Nat} {q : Query}

def sites : List Nat := [116,176,216,244,280,316,408]

theorem trapAt {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s t loc r d) (site : loc ∈ sites) :
    (engine .linux p env).pc t ≠ some p.ret ∧
    (engine .linux p env).step t = some (.native (some ⟨plus p.entry loc,4,[]⟩) .kernel) := by
  have fetch : p.localCode .bind (profile .linux) t.pc ∧
      (prog .bind (profile .linux) p).fetchMem t.mem t.pc = some (.system false 0) := by
    simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at site
    rcases site with h0|h0|h0|h0|h0|h0|h0 <;> subst loc
    · exact fetched (t := t) e h.broad e.program (fun _ => Or.inl) e.geometry.code
        ⟨29,by decide⟩ (.system false 0) (by rfl) h.here
    · exact fetched (t := t) e h.broad e.program (fun _ => Or.inl) e.geometry.code
        ⟨44,by decide⟩ (.system false 0) (by rfl) h.here
    · exact fetched (t := t) e h.broad e.program (fun _ => Or.inl) e.geometry.code
        ⟨54,by decide⟩ (.system false 0) (by rfl) h.here
    · exact fetched (t := t) e h.broad e.program (fun _ => Or.inl) e.geometry.code
        ⟨61,by decide⟩ (.system false 0) (by rfl) h.here
    · exact fetched (t := t) e h.broad e.program (fun _ => Or.inl) e.geometry.code
        ⟨70,by decide⟩ (.system false 0) (by rfl) h.here
    · exact fetched (t := t) e h.broad e.program (fun _ => Or.inl) e.geometry.code
        ⟨79,by decide⟩ (.system false 0) (by rfl) h.here
    · exact fetched (t := t) e h.broad e.program (fun _ => Or.inl) e.geometry.code
        ⟨102,by decide⟩ (.system false 0) (by rfl) h.here
  obtain ⟨away,back⟩ := Loaded.gates e fetch.1
  refine ⟨fun he => back (Option.some.inj he),?_⟩
  change advance .bind (profile .linux) p t = _
  simp only [advance,h.live,away,fetch.2,Option.bind_eq_bind,Option.bind_some]
  have obs : observe t (.system false 0) = ⟨plus p.entry loc,4,[]⟩ := by simp [observe,h.here]
  rw [obs]
  rfl

theorem prepare {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s t loc r d) (dest : (transfer .linuxArm q).dest = .kernel)
    (link : (transfer .linuxArm q).resume = loc+4)
    (params : Arguments .linuxArm p .kernel (args t) t.mem.read8 (t.mem.readSized .W32 false) q) :
    Ready .linux p t .kernel q ∧ Parked .linux p s t r d q := by
  have ret : t.pc+4 = resume .linuxArm p q := by
    rw [resume,link,h.here]
    simp [plus,BitVec.add_assoc,BitVec.ofNat_add]
  refine ⟨⟨dest,h.live,h.sp,alignedFrame (os := .linux) e.geometry,ret,?_,?_,params⟩,
    h.toKept,h.broad,h.stored,h.sp,ret,h.x18,h.vec,h.tp⟩
  · exact fun v n room => h.broad.readable _ _ (e.stackRead v n room)
  · exact fun v n room => (h.broad.writeable _ _).trans (e.stackWrite v n room)

theorem kernel {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (grants : ShellBind.Allowed .linux w env) (h : Positioned .linux p s t loc r d)
    (site : loc ∈ sites) (plain : Plain q) (dest : (transfer .linuxArm q).dest = .kernel)
    (link : (transfer .linuxArm q).resume = loc+4)
    (params : Arguments .linuxArm p .kernel (args t) t.mem.read8 (t.mem.readSized .W32 false) q) :
    Block (model .linux) p t env q [trap p loc 4 q]
      (fun u => Resumed .linux p s u (loc+4) r d env q) := by
  obtain ⟨ready,parked⟩ := prepare e h dest link params
  obtain ⟨back,step⟩ := trapAt (env := env) e h site
  intro cs ys post tail
  refine Executes.invoke (eng := engine .linux p env) (ev := some ⟨plus p.entry loc,4,[]⟩)
    (port := .kernel) (xs := ys) back step ready
    (possible (os := .linux) plain grants t) ?_
  intro u rep
  have next := Reply.plain (env := env) (u := u) e.geometry parked plain rep
  apply tail
  rw [← link]
  exact next

end Quic.ShellUDP.Bind.ARM64.BindProof
