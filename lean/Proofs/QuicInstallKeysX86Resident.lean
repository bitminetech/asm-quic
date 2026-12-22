import Expected.QuicInstallKeysX86Outcome
import Proofs.QuicInstallKeysX86Restore
import Proofs.QuicInstallKeysMemory
namespace Quic.InstallKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InstallKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 800000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS} {k : Direction} {done : List UInt8}

def resume (base : Val) : Direction → Val
  | .rx => base+66
  | .tx => base+83

structure Resident (base : Val) (s t : Cpu) (done : List UInt8) : Prop where
  live : t.ms = none
  df : t.flags.df = false
  stack : saved s t
  progress : Progress (bottom s) 1632 (pointers base s) s.mem.read t.mem.read done

structure Held (base : Val) (s t : Cpu) : Prop where
  space : t.regs.r12 = record (pointers base s)
  tx : t.mem.readSize .q (spillAddress s 11) = (args (pointers base s) s.mem.read .tx).secret

structure Ready (base : Val) (s t : Cpu) (k : Direction) (done : List UInt8) : Prop
    extends Resident base s t done, Held base s t where
  pc : t.rip = childPC base
  sp : t.regs.rsp = spillAddress s 12
  ret : Quic.DeriveKeys.X86_64.returnPC t = resume base k
  params : Quic.DeriveKeys.X86_64.pointers (childPC base) t = args (pointers base s) s.mem.read k

structure Returned (base : Val) (s t : Cpu) (k : Direction) (done : List UInt8) : Prop
    extends Resident base s t done, Held base s t where
  pc : t.rip = resume base k
  sp : t.regs.rsp = s.regs.rsp-88
  result : t.regs.rax = atByte (record (pointers base s)) k.start + 48

theorem bottomNat (e : Entry base s) : (bottom s).toNat = s.regs.rsp.toNat-1624 := by
  unfold bottom
  rw [BitVec.toNat_sub_of_le (show (1624 : Val).toNat ≤ s.regs.rsp.toNat from e.stackLower)]
  rfl

theorem off (e : Entry base s) : stackFree s a ↔ ¬within (bottom s) 1632 a := by
  unfold stackFree outside within
  rw [bottomNat e]
  omega

theorem Resident.cell (r : Resident base s t done) (e : Entry base s) (len : done.length ≤ 96)
    (a : Val) (h : clear s a) : t.mem.read a = s.mem.read a :=
  r.progress.frame a ((off e).mp h.1) (Quic.DeriveKeys.subspan len (fun w => h.2 (.inr w)))

theorem Resident.image (r : Resident base s t done) (e : Entry base s) (len : done.length ≤ 96) :
    readsImage t.mem.read base x86Image :=
  imageKept e (fun a h g => r.cell e len a ⟨h,g⟩)

theorem start (e : Entry base s) : Resident base s (afterPush .currentUnix s 6) [] := by
  refine ⟨e.running,e.forward,⟨fun i hi => savedWord e 6 (by decide) hi,?_⟩,beginFrame ?_⟩
  · change (spills s 6).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp
    apply read_word_unchanged
    intro i hi
    apply prologueAway e 6 (by decide)
    have := e.stackLower
    have := e.stackUpper
    unfold outside
    rw [offset_nat _ _ (by omega)]
    omega
  · intro a free
    apply prologueAway e 6 (by decide)
    have := e.stackLower
    unfold within at free
    rw [bottomNat e] at free
    unfold outside
    omega

theorem Resident.store {j : Nat} (lower : 6 < j) (upper : j ≤ 12) (r : Resident base s t done) (e : Entry base s) (ret : Val) (len : done.length ≤ 96)
    (mem : u.mem = t.mem.writeSize .q (spillAddress s j) ret)
    (live : u.ms = none) (df : u.flags.df = false) : Resident base s u done := by
  have same (a : Val) (far : ¬within (bottom s) 1632 a) : u.mem.read a = t.mem.read a := by
    rw [mem]
    apply writeAway e _ _ _ (by omega) upper
    have := e.stackLower
    unfold within at far
    rw [bottomNat e] at far
    unfold outside
    omega
  refine ⟨live,df,⟨?_,?_⟩,⟨?_,fun a h g => (same a h).trans (r.progress.frame a h g)⟩⟩
  · intro i hi
    rw [mem,read_other_word e _ _ (by omega) upper (by omega)]
    exact r.stack.1 i hi
  · have eq := read_other_word (i:=0) (k:=j) e t.mem ret (by decide) upper (by omega)
    rw [show spillAddress s 0 = s.regs.rsp from BitVec.sub_zero _] at eq
    rw [mem]
    exact eq.trans r.stack.2
  · refine Eq.trans ?_ r.progress.committed
    apply Quic.ExpandLabel.collect_eq
    intro i hi
    exact same _ (e.inputs.out.away (by omega))

theorem Ready.low (r : Ready base s t k done) : Quic.DeriveKeys.X86_64.bottom t = bottom s := by
  rw [Quic.DeriveKeys.X86_64.bottom,r.sp,spillAddress,BitVec.sub_sub];rfl

theorem Ready.addr (r : Ready base s t k done) :
    t.regs.rsi = atByte (record (pointers base s)) k.start := congrArg Quic.DeriveKeys.Args.dst r.params

end Quic.InstallKeys.X86_64
