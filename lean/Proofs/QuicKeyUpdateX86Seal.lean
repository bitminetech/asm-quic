import Proofs.QuicKeyUpdateX86Launch
namespace Quic.KeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.KeyUpdate.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS}

variable {x y : Cpu} {d : Side} {ra : Nat}


open Quic.ExpandLabel (collect)
open Quic.Copy.X86_64 (Executes)
variable {src : Val} {i k : Nat}

def startLog (base : Val) (s : Cpu) :=
  moveReturnLog base s ++ [Event.mk (base+171) 3 []] ++ launchLog base s

def Prefix (base : Val) (s t : Cpu) :=
  ∃ a b c d, Path base s (firstLog base s) a ∧
    Executes (copyPC base) (copyLog base s (s.regs.rbx+1608) 1944 48) a b ∧
    Path base b (moveLog base s) c ∧
    Executes (copyPC base) (copyLog base s (s.regs.rbx+1896) 1608 48) c d ∧
    Path base d (startLog base s) t ∧
    Copied (bottom s) 1856 (pointers base s) (s.regs.rbx+1608) 1944 48 s.mem.read b.mem.read ∧
    Copied (bottom s) 1856 (pointers base s) (s.regs.rbx+1896) 1608 48 b.mem.read t.mem.read

theorem prepare (e : Entry base s) : ∃ t, Prefix base s t ∧ Launched base s t .client := by
  obtain ⟨a,b,pre,save,saved⟩ := savePathRX e
  obtain ⟨c,d,mid,move,moved⟩ := movePathRX e saved
  obtain ⟨u,path,r,pc,sp,mem,space,_⟩ := moveReturn e moved.toResident moved.pc moved.sp
  have init := single171 (s:=u) (r.image e) pc r.live
  have pc' : u.rip+3 = base+174 := by rw [pc,BitVec.add_assoc];rfl
  have ready : Start base s (op171 u) .client :=
    ⟨⟨r.live,r.df,r.stack,r.owner,r.frame⟩,pc',sp,space.trans moved.space,rfl⟩
  obtain ⟨t,call,h,free⟩ := launch e ready
  change Outside (bottom s) 1856 u.mem.read t.mem.read at free
  rw [mem] at free
  exact ⟨t,⟨a,b,c,d,pre,save,mid,move,(path.trans init).trans call,saved.save,
    moved.move.after free (e.inputs.span (by decide) (by decide))⟩,h⟩

structure Sealed (base : Val) (s t u : Cpu) (d : Side) : Prop extends Resident base s u where
  pc : u.rip = base+278
  sp : u.regs.rsp = work s
  space : u.regs.r12 = s.regs.rbx+1336
  count : u.regs.r13 = index d
  copy : Copied (bottom s) 1856 (pointers base s) (work s+32) d.slot 32 t.mem.read u.mem.read

def sealLog (base : Val) (s : Cpu) := sealAlignLog base s ++ sealHeaderLog base s

theorem commitSecret (e : Entry base s) (r : Launched base s t d) (h : AfterExpand base s t u d 229) :
    ∃ v w, Path base u (sealLog base s) v ∧
      Executes (copyPC base) (copyLog base s (work s+32) d.slot 32) v w ∧ Sealed base s u w d := by
  obtain ⟨⟨live,pc,sp⟩,_,space,cnt,sec⟩ := h
  obtain ⟨a,path,arg,mem,back,idx⟩ := sealAlign e live pc sp (sec.trans r.secret)
  obtain ⟨v,head,ready,out,temp,baseReg,num⟩ := sealHeader e arg
  obtain ⟨w,run,done⟩ := copyCall e ready (secretTransfer e d)
  rw [mem] at out temp
  exact ⟨v,w,path.trans head,run,done.toResident,done.pc,done.sp,
    done.space.trans (baseReg.trans (back.trans (space.trans r.space))),
    done.index.trans (num.trans (idx.trans (cnt.trans r.count))),
    ⟨done.record.data.trans temp,done.record.frame.before out⟩⟩

def branchLog (base : Val) : List Event :=
  [⟨base+298,3,[]⟩,
   ⟨base+301,4,[]⟩,
   ⟨base+305,6,[]⟩]

def afterIndex (base : Val) (d : Side) : Val :=
  match d with
  | .client => base+174
  | .server => base+311

theorem branchPath (e : Entry base s) (r : Resident base s t) (pc : t.rip = base+298)
    (cnt : t.regs.r13 = index d) :
    ∃ u, Path base t (branchLog base) u ∧ Resident base s u ∧ u.rip = afterIndex base d ∧
      u.regs.rsp = t.regs.rsp ∧ u.mem = t.mem ∧ u.regs.r12 = t.regs.r12 ∧ u.regs.r13 = index d+1 := by
  have p298 := single298 (s:=t) (r.image e) pc r.live
  let v298 := op298 t
  have pc301 : v298.rip = base+301 := by
    change t.rip+3 = _
    rw [pc,BitVec.add_assoc];rfl
  have p301 := single301 (s:=v298) (r.image e) pc301 r.live
  let v301 := op301 v298
  have pc305 : v301.rip = base+305 := by
    change v298.rip+4 = _
    rw [pc301,BitVec.add_assoc];rfl
  have p305 := single305 (s:=v301) (r.image e) pc305 r.live
  have flag : Cc.b.eval v301.flags = decide ((index d+1).toNat < 2) := by
    change (Flags.sub .q (t.regs.r13+1) 2 v298.flags).cf = _
    rw [cnt]
    simp [Flags.sub,Flags.subCF,Flags.fromResult,Value.uval]
  have loc : v301.rip+6#64 = base+311 := by rw [pc305,BitVec.add_assoc];rfl
  have target : v301.rip+6#64+(-137) = base+174 := by rw [loc,BitVec.add_assoc];rfl
  have valid : canonical (base+174) = true := e.codeValid 174 (by decide)
  let out := {v301 with rip := afterIndex base d}
  have eq : op305 v301 = out := by
    unfold op305 out
    rw [flag]
    cases d
    · rw [if_pos (by decide),Cpu.setRipChecked,target,if_pos valid];rfl
    · rw [if_neg (by decide),loc];rfl
  rw [eq] at p305
  exact ⟨out,p298.trans (p301.trans (p305)),⟨r.live,r.df,r.stack,r.owner,r.frame⟩,rfl,rfl,rfl,rfl,
    congrArg (fun x : Val => x+1) cnt⟩

def doneLog (base : Val) (s : Cpu) := sealReturnLog base s ++ branchLog base

theorem donePath (e : Entry base s) (h : Sealed base s t u d) :
    ∃ v, Path base u (doneLog base s) v ∧ Resident base s v ∧ v.rip = afterIndex base d ∧
      v.regs.rsp = work s ∧ v.mem = u.mem ∧ v.regs.r12 = s.regs.rbx+1336 ∧ v.regs.r13 = index d+1 := by
  obtain ⟨a,p,r,pc,sp,mem,space,cnt⟩ := sealReturn e h.toResident h.pc h.sp
  obtain ⟨v,q,rv,pv,sv,mv,bv,iv⟩ := branchPath e r pc (cnt.trans h.count)
  exact ⟨v,p.trans q,rv,pv,sv.trans sp,mv.trans mem,bv.trans (space.trans h.space),iv⟩

def repeatLog (base : Val) (s : Cpu) := doneLog base s ++ launchLog base s

theorem again (e : Entry base s) (h : Sealed base s t u .client) :
    ∃ v, Path base u (repeatLog base s) v ∧ Launched base s v .server ∧
      Copied (bottom s) 1856 (pointers base s) (work s+32) 1832 32 t.mem.read v.mem.read := by
  obtain ⟨a,p,r,pc,sp,mem,space,cnt⟩ := donePath e h
  have ready : Start base s a .server := ⟨r,pc,sp,space,cnt⟩
  obtain ⟨v,q,hv,free⟩ := launch e ready
  rw [mem] at free
  exact ⟨v,p.trans q,hv,h.copy.after free (e.inputs.slotSpan .client)⟩

end Quic.KeyUpdate.X86_64
