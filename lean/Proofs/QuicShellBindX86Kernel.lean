import Proofs.QuicShellBindX86Reply

namespace Quic.ShellUDP.Bind.X86_64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {env : ShellBind.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellBind (Input Replies)
variable {w : Input} {off : Nat} {fd : Word}


open Quic.ShellBind (Report)
variable {r : Report} {d : Option Word} {loc : Nat} {q : Query}

def sites : List Nat := [103,164,211,242,278,313,401]

theorem trapAt {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s t loc r d) (site : loc ∈ sites) :
    (engine .linux p env).pc t ≠ some p.ret ∧
    (engine .linux p env).step t = some (.native (some ⟨plus p.entry loc,2,[]⟩) .kernel) := by
  have fetchAt : (p.body .bind (profile .linux)).Contains t.rip ∧
      fetch t 2 = some .syscall ∧ width .bind (profile .linux) loc = 2 ∧ loc < 2^64 := by
    simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at site
    rcases site with h0|h0|h0|h0|h0|h0|h0 <;> subst loc
    · obtain ⟨hit,read⟩ := bodyFetch (t := t) e h.broad 103 2 (by decide) (by decide)
        .syscall (by rfl) h.here h.live
      exact ⟨hit,read,by decide,by decide⟩
    · obtain ⟨hit,read⟩ := bodyFetch (t := t) e h.broad 164 2 (by decide) (by decide)
        .syscall (by rfl) h.here h.live
      exact ⟨hit,read,by decide,by decide⟩
    · obtain ⟨hit,read⟩ := bodyFetch (t := t) e h.broad 211 2 (by decide) (by decide)
        .syscall (by rfl) h.here h.live
      exact ⟨hit,read,by decide,by decide⟩
    · obtain ⟨hit,read⟩ := bodyFetch (t := t) e h.broad 242 2 (by decide) (by decide)
        .syscall (by rfl) h.here h.live
      exact ⟨hit,read,by decide,by decide⟩
    · obtain ⟨hit,read⟩ := bodyFetch (t := t) e h.broad 278 2 (by decide) (by decide)
        .syscall (by rfl) h.here h.live
      exact ⟨hit,read,by decide,by decide⟩
    · obtain ⟨hit,read⟩ := bodyFetch (t := t) e h.broad 313 2 (by decide) (by decide)
        .syscall (by rfl) h.here h.live
      exact ⟨hit,read,by decide,by decide⟩
    · obtain ⟨hit,read⟩ := bodyFetch (t := t) e h.broad 401 2 (by decide) (by decide)
        .syscall (by rfl) h.here h.live
      exact ⟨hit,read,by decide,by decide⟩
  obtain ⟨hit,read,widthOk,bound⟩ := fetchAt
  obtain ⟨away,back⟩ := Loaded.gates e (.inl hit)
  have no : ((image .bind (profile .linux)).imports.any (fun b => b.thunk+p.slide == t.rip)) = false := rfl
  have diff : (t.rip-p.entry).toNat = loc := by
    rw [h.here,plus,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  refine ⟨fun he => back (Option.some.inj he),?_⟩
  change advance .bind (profile .linux) p t = _
  simp only [advance,h.live,Option.isNone_none,away,no,Bool.false_eq_true,if_false,diff,widthOk,read]
  rw [h.here]
  rfl

theorem prepare {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s t loc r d) (dest : (transfer .linuxX86 q).dest = .kernel)
    (link : (transfer .linuxX86 q).resume = loc+2)
    (params : Arguments .linuxX86 p .kernel (args .linux t) t.mem.read (t.mem.readSize .d) q) :
    Ready .linux p t .kernel q ∧ Parked .linux p s t r d q := by
  have ret : t.rip+2 = resume .linuxX86 p q := by
    rw [resume,link,h.here]
    simp [plus,BitVec.add_assoc,BitVec.ofNat_add]
  have link' : t.rip+2 = resume .linuxX86 p q ∧ t.regs.rsp = p.frame .bind .linuxX86 := ⟨ret,h.sp⟩
  exact ⟨⟨dest,h.live,h.df,alignedFrame (os := .linux) e.geometry,link',(fun bad => by cases bad),params⟩,
    h.toKept,h.broad,h.stored,link',h.fs,h.gs,h.csr⟩

theorem kernel {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (grants : ShellBind.Allowed .linux w env) (h : Positioned .linux p s t loc r d)
    (site : loc ∈ sites) (plain : Plain q) (dest : (transfer .linuxX86 q).dest = .kernel)
    (link : (transfer .linuxX86 q).resume = loc+2)
    (params : Arguments .linuxX86 p .kernel (args .linux t) t.mem.read (t.mem.readSize .d) q) :
    Block (model .linux) p t env q [trap p loc 2 q]
      (fun u => Resumed .linux p s u (loc+2) r d env q) := by
  obtain ⟨ready,parked⟩ := prepare e h dest link params
  obtain ⟨back,step⟩ := trapAt (env := env) e h site
  intro cs ys post tail
  refine Executes.invoke (eng := engine .linux p env) (ev := some ⟨plus p.entry loc,2,[]⟩)
    (port := .kernel) (xs := ys) back step ready
    (possible (os := .linux) plain grants t) ?_
  intro u rep
  have next := Reply.plain (env := env) (u := u) e.geometry parked plain rep
  apply tail
  rw [← link]
  exact next

end Quic.ShellUDP.Bind.X86_64.BindProof
