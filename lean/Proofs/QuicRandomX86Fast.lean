import Proofs.QuicRandomX86Moved
namespace Quic.Random.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Random.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {off n k i j : Nat} {v : Cpu} {m l : Mem} {p x : Val}

structure Source (s t : Cpu) (m : Mem) : Prop where
  data : Advanced s t m
  hash : HasDigest s t m

theorem Source.save (h : Source s t m) (e : Entry win base s) (slot : k = 26 ∨ k = 8 ∨ k = 9)
    (x : Val) : Source s t (m.writeSize .q (spillAddress s k) x) := by
  have lo := e.stackLower
  have hi := e.stackUpper
  have dg := digestNat e
  refine ⟨h.data.keep e (fun _ hp => scratchWrite e (by omega) (by omega) hp),?_⟩
  refine Eq.trans ?_ h.hash
  apply List.map_congr_left
  intro i hi'
  have small := List.mem_range.mp hi'
  apply congrArg UInt8.ofBitVec
  apply writeN_outside
  intro j hj same
  change j < 8 at hj
  have eq := slotByte e (n:=k) (by omega) hj
  have a : (offset (digestPtr s) i).toNat = (digestPtr s).toNat+i := offset_nat _ _ (by omega)
  rw [same] at a
  rcases slot with rfl|rfl|rfl <;> omega

theorem countSlot (sp : u.regs.rsp = s.regs.rsp-200) :
    u.regs.rsp+128 = spillAddress s 9 := by
  rw [sp,spillAddress,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl

theorem destSlot (sp : u.regs.rsp = s.regs.rsp-200) :
    u.regs.rsp+136 = spillAddress s 8 := by
  rw [sp,spillAddress,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl

structure CopyStart (base : Val) (s t v : Cpu) (off n : Nat) : Prop where
  pc : v.rip = copyPC base
  live : v.ms = none
  df : v.flags.df = false
  sp : v.regs.rsp = spillAddress s 26
  node : v.regs.r15 = s.regs.r15
  count : v.regs.r12 = BitVec.ofNat 64 (n-min 32 n)
  arg : v.regs.rdx = spillAddress s 9
  src : v.regs.rsi = digestPtr s
  dest : v.regs.rdi = cursor s off
  amount : v.mem.readSize .q (spillAddress s 9) = BitVec.ofNat 64 (min 32 n)
  last : v.mem.readSize .q (spillAddress s 8) = offset (cursor s off) (min 32 n)
  ret : v.mem.readSize .q (spillAddress s 26) = base+211
  source : Source s t v.mem

def fastLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+176,2,[]⟩,⟨base+178,8,[(.write,spillAddress s 9,8)]⟩,⟨base+186,4,[]⟩,
   ⟨base+190,8,[(.write,spillAddress s 8,8)]⟩,⟨base+198,8,[]⟩,⟨base+206,5,[(.write,spillAddress s 26,8)]⟩]

theorem fastPath (e : Entry win base s) (h : Selected base s t u off n 176)
    (branch : Cc.ne.eval u.flags = false) :
    ∃ w, Path base u (fastLog base s) w ∧ CopyStart base s t w off n := by
  have code := h.data.stable.code e
  have pc : u.rip = base+176 := h.pc
  have p := single176No code pc h.live branch
  let a := op176No u
  have pcA : a.rip = base+178 := by change u.rip+2 = _;rw [pc,BitVec.add_assoc];rfl
  have q := single178 (s:=a) code pcA h.live
  have a9 : a.regs.rsp+128 = spillAddress s 9 := countSlot h.sp
  rw [a9] at q
  let b := op178 a
  have hb : Source s t b.mem := by
    change Source s t (a.mem.writeSize .q (a.regs.rsp+128) a.regs.rdx)
    rw [a9]
    exact Source.save ⟨h.data,h.hash⟩ e (by decide) _
  have pcB : b.rip = base+186 := by change a.rip+8 = _;rw [pcA,BitVec.add_assoc];rfl
  have r := single186 (hb.data.stable.code e) pcB h.live
  let c := op186 b
  have pcC : c.rip = base+190 := by change b.rip+4 = _;rw [pcB,BitVec.add_assoc];rfl
  have z := single190 (s:=c) (hb.data.stable.code e) pcC h.live
  have a8 : c.regs.rsp+136 = spillAddress s 8 := destSlot h.sp
  rw [a8] at z
  let d := op190 c
  have hd : Source s t d.mem := by
    change Source s t (c.mem.writeSize .q (c.regs.rsp+136) c.regs.rcx)
    rw [a8]
    exact hb.save e (by decide) _
  have pcD : d.rip = base+198 := by change c.rip+8 = _;rw [pcC,BitVec.add_assoc];rfl
  have y := single198 (hd.data.stable.code e) pcD h.live
  let f := op198 d
  have pcF : f.rip = base+206 := by change d.rip+8 = _;rw [pcD,BitVec.add_assoc];rfl
  have resume : f.rip+5#64 = base+211 := by rw [pcF,BitVec.add_assoc];rfl
  have can : canonical (copyPC base) = true := by
    simpa [offset] using (e.copySeparate 0 (by decide)).2
  have sp : f.regs.rsp-8 = spillAddress s 26 := by
    change u.regs.rsp-8 = _
    rw [h.sp,BitVec.sub_sub];rfl
  let out := {f with regs := {f.regs with rsp := spillAddress s 26}, rip := copyPC base, mem := f.mem.writeSize .q (spillAddress s 26) (base+211)}
  have exec : step ⟨.call (.rel (-803)),5⟩ f = out := by
    rw [call_effect f _ h.live (by rw [resume];exact can),resume]
    simp only [Cpu.push,Cpu.setRip,Cpu.writeMem,Cpu.setReg,Regs.set,Regs.get]
    rw [show f.regs.rsp-BitVec.ofNat 64 Size.q.bytes = spillAddress s 26 from sp]
    rfl
  have jump := one (s:=f) (off:=206) (hd.data.stable.code e) (by decide +kernel) pcF h.live (dec206 win) exec
  unfold observe at jump
  rw [pcF,sp] at jump
  refine ⟨_,p.trans (q.trans (r.trans (z.trans (y.trans jump)))),rfl,h.live,h.df,rfl,h.node,h.count,
    a9,h.src,h.dest,?_,?_,read_write_word _ _ _,hd.save e (by decide) _⟩
  · change (d.mem.writeSize .q (spillAddress s 26) (base+211)).readSize .q (spillAddress s 9) = _
    rw [read_other_word e _ _ (by decide) (by decide) (by decide)]
    change ((a.mem.writeSize .q (a.regs.rsp+128) a.regs.rdx).writeSize .q (c.regs.rsp+136) c.regs.rcx).readSize .q _ = _
    rw [a8,a9,read_other_word e _ _ (by decide) (by decide) (by decide),read_write_word]
    exact h.amount
  · change (d.mem.writeSize .q (spillAddress s 26) (base+211)).readSize .q (spillAddress s 8) = _
    rw [read_other_word e _ _ (by decide) (by decide) (by decide)]
    change (c.mem.writeSize .q (c.regs.rsp+136) c.regs.rcx).readSize .q _ = _
    rw [a8,read_write_word]
    change u.regs.rdi+u.regs.rdx = _
    rw [h.dest,h.amount];rfl

#print axioms fastPath
end Quic.Random.X86_64
