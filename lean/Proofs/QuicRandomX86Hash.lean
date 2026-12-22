import Proofs.QuicRandomX86Setup
namespace Quic.Random.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Random.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {off n k i j : Nat} {v : Cpu} {m l : Mem} {p x : Val}

open Crypto.X86_64

def events (pc : Val) (s : Cpu) := callEvents pc s (message s)

theorem sameEvents {s' t' u' : Cpu} (h : Entered win base s t u) (g : Entered win base s' t' u')
    (pub : Public s s') :
    events (shaPC win base) u = events (shaPC win base) u' := by
  refine same_call_events ⟨?_,?_,?_,h.ret.trans g.ret.symm,rfl,h.size.trans g.size.symm⟩
  · change u.regs.rdi = u'.regs.rdi
    rw [h.arg,g.arg,buf,buf,pub.1]
  · change u.regs.rsi = u'.regs.rsi
    rw [h.dst,g.dst,digestPtr,digestPtr,pub.1]
  · change u.regs.rsp = u'.regs.rsp
    rw [h.sp,g.sp,pub.1]

private theorem extract_read_low (v : Val) (b : BitVec 8) :
    ((v <<< 8) ||| b.setWidth 64).extractLsb' 0 8 = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, show i < 64 by omega]

private theorem extract_read_next (v : Val) (b : BitVec 8) (k : Nat) (hk : k < 7) :
    ((v <<< 8) ||| b.setWidth 64).extractLsb' (8*(k+1)) 8 = v.extractLsb' (8*k) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have index : 8*(k+1)+i-8 = 8*k+i := by omega
  have outside : b.getLsbD (8*(k+1)+i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  simp [hi, show 8*(k+1)+i < 64 by omega, show ¬ (8*(k+1)+i < 8) by omega, index, outside]
  exact (BitVec.getLsbD_eq_getElem (by omega)).symm

private theorem extract_readN (m : Mem) (p : Val) (n k : Nat) (kn : k < n) (k8 : k < 8) :
    (m.readN p n).extractLsb' (8*k) 8 = m.read (p + BitVec.ofNat 64 k) := by
  induction n generalizing p k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simpa only [Mem.readN, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
        using extract_read_low (m.readN (p+1) n) (m.read p)
    | succ k =>
      rw [Mem.readN, extract_read_next _ _ _ (by omega), ih _ _ (by omega) (by omega)]
      congr 1
      rw [BitVec.ofNat_add]
      rw [BitVec.add_assoc,BitVec.add_comm (1 : Val)];rfl

theorem wordLE (m : Mem) : LittleEndian (m.readSize .q) m.read :=
  fun p k hk => extract_readN m p 8 k hk hk


def HasDigest (s t : Cpu) (m : Mem) :=
  collect m.read (digestPtr s) 32 =
    block (collect s.mem.read (key s) 32) (t.mem.readSize .q (counter s))

structure Hashed (base : Val) (s t v : Cpu) : Prop where
  pc : v.rip = base+144
  live : v.ms = none
  df : v.flags.df = false
  sp : v.regs.rsp = s.regs.rsp-200
  node : v.regs.r15 = s.regs.r15
  cursor : v.regs.rbp = t.regs.rbp
  count : v.regs.r12 = t.regs.r12
  data : Advanced s t v.mem
  hash : HasDigest s t v.mem

theorem resumed (e : Entry win base s) (start : Head base s off n t) (h : Entered win base s t u)
    (result : ShaReturn u v) (df : v.flags.df = u.flags.df) : Hashed base s t v := by
  have lo := e.stackLower
  have nv := result.2.2.2.2.1
  simp only [nonvolatile,Prod.mk.injEq] at nv
  refine ⟨result.1.trans h.ret,result.2.2.1,df.trans h.df,?_,nv.2.2.2.2.2.trans h.node,
    nv.2.1.trans h.cursor,nv.2.2.1.trans h.count,h.data.toAdvanced.keep e ?_,?_⟩
  · rw [result.2.1,h.sp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  · have frame := result.2.2.2.2.2.2
    rw [h.dst,h.spNat e,show (digestPtr s).toNat = s.regs.rsp.toNat-104 from slotNat e (n:=13) (by decide)] at frame
    intro p hp
    unfold scratchFree outside at hp
    apply frame <;> unfold outside <;> omega
  · have out := result.2.2.2.2.2.1
    unfold digest at out
    rw [h.arg,h.dst,h.data.placed.packed.headers.2.2] at out
    unfold HasDigest
    rw [← start.stable.keyBytes e]
    exact out.trans (h.data.placed.packed.digest (wordLE _) (wordLE _))

theorem middle (e : Entry win base s) (start : Head base s off n t) (h : Entered win base s t u) :
    let pc := shaPC win base
    ∃ v, ObservedExecution pc u (events pc u) v ∧
      returnAt pc (events pc u).length u = some v ∧
      (events pc u).length = Native.steps 40 ∧ Hashed base s t v := by
  obtain ⟨v,ret,result,run⟩ := sha256_observed _ _ _ _ (setup e h)
  have lo := e.stackLower
  obtain ⟨_,exec,_⟩ := returnAt_execution ret
  refine ⟨v,run,?_,?_,resumed e start h (post (setup e h) (by rw [h.spNat e];omega) result run)
    (congrArg (fun p => p.2.2.2.2.2) exec.platform)⟩
  · unfold events
    rw [callEvents_length]
    exact ret
  · unfold events
    rw [callEvents_length,h.size];rfl

#print axioms middle
end Quic.Random.X86_64
