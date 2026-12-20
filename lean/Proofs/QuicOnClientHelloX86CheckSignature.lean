import Proofs.QuicOnClientHelloProtocolStore
import Proofs.QuicOnClientHelloX86ExecuteSignature
import Proofs.QuicOnClientHelloX86SignatureSites

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.TPRead (Wire)
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

def checkSigLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+2156,7,[]⟩,
   ⟨b.entry+2163,5,[]⟩,
   ⟨b.entry+2168,5,[]⟩,
   ⟨b.entry+2173,5,[(.write,b.fp p-8,8)]⟩]

theorem checkSigScope (e : Loaded l a) : Scoped os.profile a.b (checkSigLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2156)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2163)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2168)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2173)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,a.b.fp os.profile-8,8))
      (show writes os.profile a.b (a.b.fp os.profile-8) 8 from
        .inr (.inl (g.retSlot (by cases os <;> rfl)).1)))) ?_
  exact .empty

private theorem setupFrame (s : Cpu) (f : Framed a s) (alive : s.ms = none) :
    let u := inst2156 s
    let v := inst2163 u
    let w := inst2168 v
    let x := inst2173 w
    Framed a u ∧ Framed a v ∧ Framed a w ∧ u.ms = none ∧ v.ms = none ∧ w.ms = none ∧
    x.ms = none ∧ w.regs.rsp = s.regs.rsp ∧
    x.mem = s.mem.writeSize .q (s.regs.rsp-8) (w.rip+5) ∧
    x.regs.rsp = s.regs.rsp-8 ∧ x.regs.rdi = s.regs.r14+8024 ∧
    x.regs.rsi = s.regs.rsp+32 ∧ x.regs.rdx = s.regs.rsp+40 ∧
    Quic.HeapFree.X86_64.ambient x = Quic.HeapFree.X86_64.ambient s ∧
    x.regs.rbx = s.regs.rbx ∧ x.regs.r12 = s.regs.r12 ∧
    x.regs.r13 = s.regs.r13 ∧ x.regs.r14 = s.regs.r14 ∧
    x.regs.rbp = s.regs.rbp ∧ x.regs.r15 = s.regs.r15 := by
  simp only [inst2156,inst2163,inst2168,inst2173,Framed,Quic.HeapFree.X86_64.ambient,
    alive,and_self, and_true,true_and]
  exact f

theorem checkSignature (e : Loaded l a) (z : SignatureImage a) (rest : Children Cpu)
    (h : Staged .signature a s cur payload xs q mark) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (Octet.decodedChildren a (protocolChildren a (signatureChildren a rest))))
      ((checkSigLog os.profile a.b).map Observation.step ++
        [.nested .signature (.inr (.inr (.inr (.inl (signatureLog os.profile a.b payload)))))]) s t ∧
      LoopAt a t 2178 (endOf cur payload) xs q mark ∧
      wordAt (bytes t.mem) (slot os.profile a.b 8) = (SigalgsOk.reference payload).2 := by
  have g := h.stage.loop.scan
  have f := g.exit
  have target := (signatureAddresses e.located e.link e.incoming.1).1
  have p0 : s.rip = a.b.entry + 2156 := f.pc
  obtain ⟨fr1,fr2,fr3,l1,l2,l3,l4,stk3,mem4,stk4,a0,a1,a2,amb,bx,x12,x13,x14,bp,x15⟩ :=
    setupFrame s f.frame f.live
  let u1 := inst2156 s
  have r0 := at_inst2156 (s := s) e f.frame f.live p0
  have p1 : u1.rip = a.b.entry + 2163 := by
    change s.rip+7 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst2163 u1
  have r1 := at_inst2163 (s := u1) e fr1 l1 p1
  have p2 : u2.rip = a.b.entry + 2168 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst2168 u2
  have r2 := at_inst2168 (s := u2) e fr2 l2 p2
  have p3 : u3.rip = a.b.entry + 2173 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  have dest : canonical (a.b.entry-2784) = true := by
    have loc := z.canonicalCode 0 (by decide)
    rw [target] at loc
    simpa [SigalgsOk.address,plus,show signatureOffset os.profile = 2784 by cases os <;> rfl] using loc
  let u4 := inst2173 u3
  have r3 := at_inst2173 (s := u3) e fr3 l3 p3 dest
  have path : Path engine os.profile a.b (checkSigLog os.profile a.b) s u4 := by
    have stk : u3.regs.rsp = a.b.fp os.profile := stk3.trans f.sp
    rw [stk] at r3
    simpa [checkSigLog,observe,p0,p1,p2,p3] using r0.append (r1.append (r2.append r3))
  have atChild : u4.rip = a.b.child .signature := by
    change u3.rip + 5 + 18446744073709546654 = _
    rw [p3,target,BitVec.add_assoc,BitVec.add_assoc,BitVec.sub_eq_add_neg]
    cases os <;> rfl
  have ret : u3.rip+5 = a.b.entry+2178 := by rw [p3,BitVec.add_assoc];rfl
  have arch : os.profile.stack = 8 := by cases os <;> rfl
  have ok := (e.geometry.retSlot arch).1
  have pushed : u4.mem = s.mem.writeSize .q (a.b.fp os.profile-8) (a.b.entry+2178) := by
    rw [← f.sp,← ret]
    exact mem4
  obtain ⟨fr,push⟩ := store_at (t := u4) (x := a.b.fp os.profile-8) (w := a.b.entry+2178)
    e (s := s) f.frame (.inr (.inl ok)) pushed
  obtain ⟨change,copied,count⟩ := protocolPush e.geometry arch push h.stage.size h.stage.copied h.stage.count
  have stack : u4.regs.rsp = a.b.fp os.profile-8 := stk4.trans (congrArg (fun v => v-8) f.sp)
  have link : u4.mem.readSize .q u4.regs.rsp = a.b.entry+2178 := by
    rw [stack,read_word _ _ (subvalid e.geometry.scratch ok)]
    change wordAt (bytes u4.mem) (a.b.fp os.profile-8) = _
    rw [push,Quic.StreamFree.Registered.wordWritten]
  have arg : u4.regs.rdi = a.b.stage := a0.trans (congrArg (fun v => v+8024) g.work)
  have cap : u4.regs.rsi = slot os.profile a.b 0 := by
    apply a1.trans
    rw [f.sp];cases os <;> rfl
  have out : u4.regs.rdx = slot os.profile a.b 8 := by
    apply a2.trans
    rw [f.sp];cases os <;> rfl
  obtain ⟨cert,key⟩ := certifySignature e z fr atChild l4 stack arg cap out h.stage.size count link copied
  obtain ⟨t,run,back,_,live,rsp,frame,mem⟩ := executeSignature e rest payload cert key
  obtain ⟨ft,store⟩ := store_at (t := t) e fr (e.geometry.slotWord (i := 8) (by omega)) mem
  obtain ⟨edit,value⟩ := protocolStore e.geometry store
  have ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient u4 := by
    have eq := frame.2.2.2
    simp only [Quic.HeapFree.X86_64.ambient,Prod.mk.injEq]
    exact ⟨frame.2.1,by have h := congrArg Cpu.fsBase eq;exact h,
      by have h := congrArg Cpu.gsBase eq;exact h,by have h := congrArg Cpu.xmm eq;exact h,
      by have h := congrArg Cpu.mxcsr eq;exact h,by have h := congrArg Cpu.mmx eq;exact h⟩
  have returned : t.rip = a.b.entry + 2178 := by rw [back];cases os <;> rfl
  refine ⟨t,(Route.block path (checkSigScope e)).append run,?_,value⟩
  refine loopChange e h.stage.loop (change.trans edit).localChange ft live returned (ambient.trans amb) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [rsp,stack,BitVec.sub_add_cancel,f.sp]
  · exact (frame.1 .rbx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans bx
  · exact (frame.1 .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans x12
  · exact (frame.1 .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans x13
  · exact (frame.1 .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans x14
  · exact (frame.1 .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans bp
  · exact (frame.1 .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans x15

end Quic.OnClientHello.X86_64
