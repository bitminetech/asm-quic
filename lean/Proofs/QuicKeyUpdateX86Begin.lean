import Proofs.QuicKeyUpdateX86Returns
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

def pushLog (base : Val) (s : Cpu) := saveLog base s.regs.rsp 6 ++ [Event.mk (base+10) 4 []]

theorem beginPath (e : Entry base s) :
    ∃ t, Path base s (pushLog base s) t ∧ Resident base s t ∧ t.rip = base+14 ∧
      t.regs.rsp = work s ∧ Outside (bottom s) 1856 s.mem.read t.mem.read := by
  have r := start e
  let a := afterPush .currentUnix s 6
  have pc : a.rip = base+10 := by change s.rip+10 = _;rw [e.pc]
  have sub := single10 (s:=a) (r.image e) pc r.live
  have sp : (op10 a).regs.rsp = work s := by
    change s.regs.rsp-48-88 = _
    rw [BitVec.sub_sub];rfl
  have loc : (op10 a).rip = base+14 := by
    change a.rip+4 = _
    rw [pc,BitVec.add_assoc];rfl
  refine ⟨op10 a,(savePath e 6 (by decide)).trans sub,⟨r.live,r.df,r.stack,r.owner,r.frame⟩,loc,sp,?_⟩
  intro a f
  apply prologueAway e 6 (by decide)
  have := e.stackLower
  unfold within at f
  rw [bottomNat e] at f
  unfold outside
  omega

def firstLog (base : Val) (s : Cpu) :=
  pushLog base s ++ saveAlignLog base s ++ saveHeaderLog base s

def moveLog (base : Val) (s : Cpu) :=
  saveReturnLog base s ++ moveAlignLog base s ++ moveHeaderLog base s

structure SavedRX (base : Val) (s t : Cpu) : Prop extends Resident base s t where
  pc : t.rip = base+76
  sp : t.regs.rsp = work s
  space : t.regs.r12 = s.regs.rbx+1336
  save : Copied (bottom s) 1856 (pointers base s) (s.regs.rbx+1608) 1944 48 s.mem.read t.mem.read

theorem savePathRX (e : Entry base s) :
    ∃ t u, Path base s (firstLog base s) t ∧
      Executes (copyPC base) (copyLog base s (s.regs.rbx+1608) 1944 48) t u ∧ SavedRX base s u := by
  obtain ⟨a,start,r,pc,sp,out⟩ := beginPath e
  obtain ⟨b,align,arm,mem,space,_⟩ := saveAlign e r pc sp
  obtain ⟨t,head,h,free,_,kept,_⟩ := saveHeader e arm
  obtain ⟨u,run,copy⟩ := copyCall e h (saveTransfer e)
  rw [mem] at free
  have recd := copy.record.before (out.trans free) (e.inputs.span (i:=1608) (by decide) (by decide))
  exact ⟨t,u,(start.trans align).trans head,run,copy.toResident,copy.pc,copy.sp,
    copy.space.trans (kept.trans space),recd⟩

structure MovedRX (base : Val) (s t u : Cpu) : Prop extends Resident base s u where
  pc : u.rip = base+151
  sp : u.regs.rsp = work s
  space : u.regs.r12 = s.regs.rbx+1336
  move : Copied (bottom s) 1856 (pointers base s) (s.regs.rbx+1896) 1608 48 t.mem.read u.mem.read

theorem movePathRX (e : Entry base s) (r : SavedRX base s t) :
    ∃ u v, Path base t (moveLog base s) u ∧
      Executes (copyPC base) (copyLog base s (s.regs.rbx+1896) 1608 48) u v ∧ MovedRX base s t v := by
  obtain ⟨a,path,live,pc,sp,mem,space,_⟩ := saveReturn e r.toResident r.pc r.sp
  obtain ⟨b,align,arm,mem',space',_⟩ := moveAlign e live pc sp (space.trans r.space)
  obtain ⟨u,head,h,free,_,kept,_⟩ := moveHeader e arm
  obtain ⟨v,run,copy⟩ := copyCall e h (moveTransfer e)
  rw [mem',mem] at free
  have recd := copy.record.before free (e.inputs.span (i:=1896) (by decide) (by decide))
  exact ⟨u,v,(path.trans align).trans head,run,copy.toResident,copy.pc,copy.sp,
    copy.space.trans (kept.trans (space'.trans (space.trans r.space))),recd⟩

end Quic.KeyUpdate.X86_64
