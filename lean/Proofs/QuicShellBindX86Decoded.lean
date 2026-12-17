import Proofs.QuicShellBindX86Change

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

open Quic.ShellSockaddr (Within)
variable {idx : Option Nat}

structure Decoded (os : OS) (p : Key) (s u : Cpu) (w : Input)
    (env : Replies) (idx : Option Nat) (t : Cpu) : Prop
    extends Stable os p s t where
  pc : t.rip = resume (profile os) p (.decode w.address.family idx)
  ctx : t.regs.rbx = u.regs.rbx
  output : t.regs.r12 = u.regs.r12
  data : Named os p w env t.mem
  change : Change p ((model os).reader u) ((model os).reader t)
    (match idx with | some n => 16+40*n+8 | none => 0) (if idx.isSome then 32 else 0)
  head : idx = none → ((model os).reader t).word p.list = ((model os).reader u).word p.list
  bytes : ∀ i : Fin 32, ((model os).reader t).byteAt (plus (decodeBuffers (profile os) p idx).output i.val) =
    ShellBind.localByte w env i.val

theorem decodeReturned (e : Loaded .bind os l p s)
    (h : DecoderEntry os p s w env idx u)
    (run : ChildRun os p env u .decode (.decode w.address.family idx) t) :
    Decoded os p s u w env idx t := by
  obtain ⟨cl,xs,bind,done⟩ := run
  have entry := decodeEntry e h bind
  obtain ⟨normal,value⟩ := Quic.ShellAddress.X86_64.completed entry done
  change ShellAddress.ByteResult w.address.family (Quic.ShellAddress.X86_64.buffers u) u.mem.read t.mem.read at value
  rw [h.pointers] at value
  have g := e.geometry
  have here := (destRoom g h.fit).1
  have valid := destValid g idx
  have fr : MemoryFrame (Within (decodeBuffers (profile os) p idx).output 32) u.mem t.mem :=
    value.2
  obtain ⟨wide,stored,safe⟩ := dataFrame g h.broad h.stored fr (by
    intro x hit
    have member := withinRegion valid here hit
    cases idx
    · exact .inl member
    · exact .inr member)
  change Quic.ShellAddress.X86_64.NormalReturn u t at normal
  obtain ⟨pc,regs,live,ambient⟩ := normal
  simp only [Quic.ShellAddress.X86_64.ambient,Prod.mk.injEq] at ambient
  obtain ⟨fs,gs,_,csr,_,df⟩ := ambient
  have sp : t.regs.rsp = p.frame .bind (profile os) := by
    rw [regs];change u.regs.rsp+8 = _
    rw [h.sp,BitVec.sub_add_cancel]
  have stable : Stable os p s t := ⟨wide,stored,live,sp,
    df.trans h.df,fs.trans h.fs,gs.trans h.gs,by rw [csr];exact h.csr⟩
  refine ⟨stable,pc.trans h.ret,(by rw [regs]),(by rw [regs]),
    namedFrame fr h.data safe,?_,?_,?_⟩
  · apply tableChange fr
    intro j hj sep hit
    have member := withinRegion valid here hit
    cases idx with
    | none =>
      exact (g.listApart _ member).2.2.2 (offset_in g.buffer
        (show inside (p.buffer .bind) p.arg 176 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hj)
    | some n =>
      obtain ⟨k,hk,same⟩ := hit
      have bound := h.fit n rfl
      change plus p.arg j = plus p.arg (16+40*n) + BitVec.ofNat 64 8 + BitVec.ofNat 64 k at same
      rw [Bind.plus_add _ _ 8,Bind.plus_add _ _ k] at same
      have := plusInj _ (by omega) (by omega) same
      simp at sep;omega
  · rintro rfl
    refine congrArg some (MemoryFrame.read64 fr _ ?_)
    rintro j hj ⟨k,hk,same⟩
    change plus p.list j = plus p.list 8 + BitVec.ofNat 64 k at same
    rw [Bind.plus_add] at same
    have := plusInj _ (by omega) (by omega) same
    omega
  · exact fun i => (value.1 i).trans (Bind.localAddress (a := profile os) (p := p) (w := w) (env := env)
      (read := u.mem.read) h.data.source idx i.val)

theorem decodeCall (e : Loaded .bind os l p s)
    (h : DecoderEntry os p s w env idx u) :
    Block (model os) p u env (.decode w.address.family idx) [.native none (.child .decode) (.decode w.address.family idx)]
      (Decoded os p s u w env idx) := by
  intro cs ys post tail
  obtain ⟨cl,bind⟩ := e.decodeLoad w.address.family idx
  have entry := decodeEntry e h bind
  obtain ⟨live,step⟩ := childGate (env := env) e.geometry e.decodeText.entry h.live h.pc
  refine Executes.invoke (eng := engine os p env) (port := .child .decode) (ev := none)
    (xs := ys) live step ?_ ?_ ?_
  · exact ⟨h.pointers,cl,bind,entry⟩
  · have total : (Quic.ShellAddress.X86_64.registered os).Bounded := (Quic.ShellAddress.X86_64.equal os).terminationAndBounds
    obtain ⟨xs,t,run⟩ := total.1 cl ⟨u,w.address.family⟩ entry
    exact ⟨t,cl,xs,bind,run⟩
  · exact fun t run => tail t (decodeReturned (env := env) e h run)


end Quic.ShellUDP.Bind.X86_64.BindProof
