import Expected.QuicAppKeysX86Invoke
import Proofs.QuicInstallKeysX86Equal
namespace Quic.InstallKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InstallKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS} {k : Direction} {done : List UInt8}


theorem restoreDF (e : Entry base s) (h : Written base s t) :
    ∃ v, Path base t (popLog base s.regs.rsp) v ∧ v.mem = t.mem ∧
      v.regs.rsp = s.regs.rsp + 8 ∧ v.rip = returnPC s ∧ v.ms = none ∧
      v.regs.rax = t.regs.rax ∧ nonvolatile v = nonvolatile s ∧ v.flags.df = t.flags.df := by
  have first := single88 (s:=t) h.code h.pc h.live
  let t0 := op88 t
  have sp0 : t0.regs.rsp = s.regs.rsp - 48 := by
    change t.regs.rsp + 40 = _
    rw [h.sp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have pc0 : t0.rip = base+92 := by
    change t.rip+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  let t1 := {t0 with regs := {t0.regs with rsp := s.regs.rsp - 40, r15 := s.regs.r15}, rip := base+94}
  have step0 : step ⟨.pop .q (.reg .r15), 2⟩ t0 = t1 := by
    rw [pop_effect t0 _ _ h.live,sp0,pc0]
    have read : t0.mem.readSize .q (s.regs.rsp-48) = s.regs.r15 := h.stack.1 5 (by decide)
    rw [read,show s.regs.rsp-48+8#64 = s.regs.rsp-40 by
      rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl,BitVec.add_assoc]
    rfl
  have h0 := one (s:=t0) (off:=92) h.code (by decide +kernel) pc0 h.live dec92 step0
  unfold observe at h0
  rw [pc0,sp0] at h0
  have pc1 : t1.rip = base+94 := rfl
  have sp1 : t1.regs.rsp = s.regs.rsp - 40 := rfl
  let t2 := {t1 with regs := {t1.regs with rsp := s.regs.rsp - 32, r14 := s.regs.r14}, rip := base+96}
  have step1 : step ⟨.pop .q (.reg .r14), 2⟩ t1 = t2 := by
    rw [pop_effect t1 _ _ h.live,sp1,pc1]
    have read : t1.mem.readSize .q (s.regs.rsp-40) = s.regs.r14 := h.stack.1 4 (by decide)
    rw [read,show s.regs.rsp-40+8#64 = s.regs.rsp-32 by
      rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl,BitVec.add_assoc]
    rfl
  have h1 := one (s:=t1) (off:=94) h.code (by decide +kernel) pc1 h.live dec94 step1
  unfold observe at h1
  rw [pc1,sp1] at h1
  have pc2 : t2.rip = base+96 := rfl
  have sp2 : t2.regs.rsp = s.regs.rsp - 32 := rfl
  let t3 := {t2 with regs := {t2.regs with rsp := s.regs.rsp - 24, r13 := s.regs.r13}, rip := base+98}
  have step2 : step ⟨.pop .q (.reg .r13), 2⟩ t2 = t3 := by
    rw [pop_effect t2 _ _ h.live,sp2,pc2]
    have read : t2.mem.readSize .q (s.regs.rsp-32) = s.regs.r13 := h.stack.1 3 (by decide)
    rw [read,show s.regs.rsp-32+8#64 = s.regs.rsp-24 by
      rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl,BitVec.add_assoc]
    rfl
  have h2 := one (s:=t2) (off:=96) h.code (by decide +kernel) pc2 h.live dec96 step2
  unfold observe at h2
  rw [pc2,sp2] at h2
  have pc3 : t3.rip = base+98 := rfl
  have sp3 : t3.regs.rsp = s.regs.rsp - 24 := rfl
  let t4 := {t3 with regs := {t3.regs with rsp := s.regs.rsp - 16, r12 := s.regs.r12}, rip := base+100}
  have step3 : step ⟨.pop .q (.reg .r12), 2⟩ t3 = t4 := by
    rw [pop_effect t3 _ _ h.live,sp3,pc3]
    have read : t3.mem.readSize .q (s.regs.rsp-24) = s.regs.r12 := h.stack.1 2 (by decide)
    rw [read,show s.regs.rsp-24+8#64 = s.regs.rsp-16 by
      rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl,BitVec.add_assoc]
    rfl
  have h3 := one (s:=t3) (off:=98) h.code (by decide +kernel) pc3 h.live dec98 step3
  unfold observe at h3
  rw [pc3,sp3] at h3
  have pc4 : t4.rip = base+100 := rfl
  have sp4 : t4.regs.rsp = s.regs.rsp - 16 := rfl
  let t5 := {t4 with regs := {t4.regs with rsp := s.regs.rsp - 8, rbp := s.regs.rbp}, rip := base+101}
  have step4 : step ⟨.pop .q (.reg .rbp), 1⟩ t4 = t5 := by
    rw [pop_effect t4 _ _ h.live,sp4,pc4]
    have read : t4.mem.readSize .q (s.regs.rsp-16) = s.regs.rbp := h.stack.1 1 (by decide)
    rw [read,show s.regs.rsp-16+8#64 = s.regs.rsp-8 by
      rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl,BitVec.add_assoc]
    rfl
  have h4 := one (s:=t4) (off:=100) h.code (by decide +kernel) pc4 h.live dec100 step4
  unfold observe at h4
  rw [pc4,sp4] at h4
  have pc5 : t5.rip = base+101 := rfl
  have sp5 : t5.regs.rsp = s.regs.rsp - 8 := rfl
  let t6 := {t5 with regs := {t5.regs with rsp := s.regs.rsp, rbx := s.regs.rbx}, rip := base+102}
  have step5 : step ⟨.pop .q (.reg .rbx), 1⟩ t5 = t6 := by
    rw [pop_effect t5 _ _ h.live,sp5,pc5]
    have read : t5.mem.readSize .q (s.regs.rsp-8) = s.regs.rbx := h.stack.1 0 (by decide)
    rw [read,show s.regs.rsp-8+8#64 = s.regs.rsp by
      exact BitVec.sub_add_cancel _ _,BitVec.add_assoc]
    rfl
  have h5 := one (s:=t5) (off:=101) h.code (by decide +kernel) pc5 h.live dec101 step5
  unfold observe at h5
  rw [pc5,sp5] at h5
  have pc6 : t6.rip = base+102 := rfl
  have sp6 : t6.regs.rsp = s.regs.rsp := rfl
  let v := (t6.setReg .q .rsp (s.regs.rsp+8#64)).setRip (returnPC s)
  have ret : continuation t6 = returnPC s := h.stack.2
  have exec : step ⟨.ret,1⟩ t6 = v := by
    rw [return_effect t6 h.live (by rw [ret];exact e.ret),ret,sp6]
  have last := one (s:=t6) (off:=102) h.code (by decide +kernel) pc6 h.live dec102 exec
  unfold observe at last
  rw [pc6,sp6] at last
  exact ⟨v,first.trans (h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans last)))))),
    rfl,rfl,rfl,h.live,rfl,rfl,rfl⟩

theorem flagDF (e : Entry base s)
    (h : Returned base s t .tx (reference (input (pointers base s) s.mem.read)).keys) :
    ∃ u, Path base t (flagLog base (record (pointers base s))) u ∧ Written base s u ∧
      u.regs.rax = record (pointers base s)+368 ∧
      Post (bottom s) 1632 (pointers base s) s.mem.read u.mem.read ∧ u.flags.df = false := by
  have code := h.image e (Nat.le_of_eq (extent _).1)
  have path := single83 (s:=t) code h.pc h.live
  rw [h.space] at path
  let a := record (pointers base s)
  have effect : (op83 t).mem = t.mem.writeSize .q a (t.mem.readSize .q a ||| 3) := by
    unfold a
    rw [← h.space];rfl
  have away (x : Val) (far : ¬within a 8 x) : (op83 t).mem.read x = t.mem.read x := by
    rw [effect]
    apply writeN_outside
    rintro i hi rfl
    have bound : a.toNat + 8 ≤ 2^64 := by
      have full : a.toNat + 496 ≤ 2^64 := e.inputs.space.bound
      omega
    exact far (Quic.HkdfExtract.inside bound hi)
  have slots (i : Nat) (hi : i ≤ 6) :
      (op83 t).mem.readSize .q (spillAddress s i) = t.mem.readSize .q (spillAddress s i) := by
    apply read_word_unchanged
    intro j hj
    apply away
    intro w
    have loc := slotByte e (n:=i) (by omega) hj
    have room := e.stackLower
    apply e.inputs.space.apart _ ⟨w.1,Nat.lt_of_lt_of_le w.2 (Nat.add_le_add_left (by decide : 8 ≤ 496) _)⟩
    unfold within
    rw [bottomNat e]
    omega
  have post : Post (bottom s) 1632 (pointers base s) s.mem.read (op83 t).mem.read := by
    apply finish e.inputs h.progress
    · rw [← wordRead,← wordRead,effect]
      exact read_write_word _ _ _
    · exact away
  refine ⟨op83 t,path,⟨?_,h.live,?_,h.sp,⟨fun i hi => (slots _ (by omega)).trans (h.stack.1 i hi),?_⟩⟩,?_,post,h.df⟩
  · exact imageKept e (fun x h w => post.frame x ((off e).mp h) w)
  · have pc : t.rip = base+83 := h.pc
    change t.rip+5 = _
    rw [pc,BitVec.add_assoc];rfl
  · have keep := slots 0 (by decide)
    rw [show spillAddress s 0 = s.regs.rsp from BitVec.sub_zero _] at keep
    exact keep.trans h.stack.2
  · change t.regs.rax = _
    rw [h.result,atByte,BitVec.add_assoc];rfl

def Sustained (os : OS) (base : Val) (s : Cpu) (log : Trace) :=
  ∃ out, RunTo os base s out log ∧ out.flags.df = false

theorem sustain (e : Entry base s) {x y} {a b c d : Cpu}
    (start : Path base (afterPush .currentUnix s 6) (startLog base s.regs.rsp) a)
    (choose : Path base a (selectLog base s.regs.rsp s.regs.rbx (role (pointers base s) s.mem.read)) d)
    (head : Path base d (rxLog base s.regs.rsp) t)
    (rx : Call os base t b x) (middle : Path base b (txLog base s.regs.rsp) c)
    (tx : Call os base c u y)
    (h : Returned base s u .tx done) (eq : done = (reference (input (pointers base s) s.mem.read)).keys) :
    Sustained os base s (trace base s.regs.rsp s.regs.rbx (role (pointers base s) s.mem.read)
      (record (pointers base s)) x y) := by
  subst done
  obtain ⟨w,path,ready,endPtr,post,forward⟩ := flagDF e h
  obtain ⟨out,last,mem,sp,pc,live,ret,regs,df⟩ := restoreDF e ready
  refine ⟨out,?_,df.trans forward⟩
  refine ⟨t,b,c,u,(((savePath e 6 (by decide)).trans start).trans choose).trans head,?_,
    rx,middle,rfl,tx,path.trans last,rfl,live,pc,sp,ret.trans endPtr,regs,?_⟩
  · simp only [trace,selectLog,List.length_append]
    split
    · exact Nat.le_refl 18
    · exact (by decide : 16 ≤ 18)
  · rw [mem];exact post

theorem equalSustained (os : OS) (base : Val) : ∀ s t,
    Entry base s ∧ Grants os base s → Entry base t ∧ Grants os base t →
    Public s t → ∃ log, Sustained os base s log ∧ Sustained os base t log := by
  rintro s t ⟨e,g⟩ ⟨f,j⟩ pub
  obtain ⟨_,pre,w⟩ := allocate e
  obtain ⟨_,pre',w'⟩ := allocate f
  obtain ⟨_,choose,m⟩ := selectPath e w
  obtain ⟨_,choose',m'⟩ := selectPath f w'
  obtain ⟨a,head,r⟩ := rxPath e m
  obtain ⟨b,head',r'⟩ := rxPath f m'
  obtain ⟨rx,c,d,ca,cb,h,h'⟩ := pair e f g j pub r r' rfl rfl
  have len {s : Cpu} : (more base s [] .rx).length ≤ 96 := by
    unfold more next
    rw [List.length_append,size]
    decide
  obtain ⟨u,mid,q⟩ := txPath e h len
  obtain ⟨v,mid',q'⟩ := txPath f h' len
  obtain ⟨tx,l,n,ia,ib,i,i'⟩ := pair e f g j pub q q' enough enough
  refine ⟨_,sustain e pre choose head ca mid ia i (finished base s),?_⟩
  obtain ⟨sp,idx,left,right,conn,_,value⟩ := pub
  have same : pointers base s = pointers base t := by simp only [pointers,conn,idx,left,right]
  rw [wordRead,wordRead] at value
  have roleEq : role (pointers base s) s.mem.read = role (pointers base t) t.mem.read := value
  rw [sp,conn,roleEq,same]
  exact sustain f pre' choose' head' cb mid' ib i' (finished base t)

#print axioms equalSustained
end Quic.InstallKeys.X86_64
