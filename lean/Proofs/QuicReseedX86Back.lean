import Expected.QuicReseedX86Outcome
import Proofs.QuicReseedX86Setup
namespace Quic.Reseed.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Reseed.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


open Crypto.X86_64

def events (pc : Val) (s : Cpu) := callEvents pc s (message s)

theorem middle (e : Entry win base s) (h : Entered win base s t) :
    ∃ u, HashRun (shaPC win base) t (events (shaPC win base) t) u := by
  obtain ⟨u,ret,result,run⟩ := sha256_observed _ _ _ _ (setup e h)
  have lo := e.stackLower
  refine ⟨u,run,?_,?_,post (setup e h) (by rw [h.spNat e];omega) result run⟩
  · unfold events
    rw [callEvents_length]
    exact ret
  · unfold events
    rw [callEvents_length,h.size];rfl

theorem sameEvents {s' t' : Cpu} (h : Entered win base s t) (g : Entered win base s' t')
    (pub : Public s s') :
    events (shaPC win base) t = events (shaPC win base) t' := by
  refine same_call_events ⟨?_,?_,?_,h.ret.trans g.ret.symm,rfl,h.size.trans g.size.symm⟩
  · change t.regs.rdi = t'.regs.rdi
    rw [h.arg,g.arg,block,block,pub.1]
  · exact h.dst.trans (pub.2.1.trans g.dst.symm)
  · change t.regs.rsp = t'.regs.rsp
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

theorem little (m : Mem) : LittleEndian (m.readSize .q) m.read :=
  fun p k hk => extract_readN m p 8 k hk hk

theorem updated (h : Entered win base s t) (result : ShaReturn t u) :
    Updated s.mem.read u.mem.read (key s) (entropy s) := by
  have out := result.2.2.2.2.2.1
  unfold digest at out
  rw [h.arg,h.dst,h.data.packed.headers.2.2] at out
  unfold Updated update
  rw [← h.data.packed.payload (little _) (little _)]
  exact out

structure Back (win : Bool) (base : Val) (s u : Cpu) : Prop where
  pc : u.rip = base+144
  live : u.ms = none
  sp : u.regs.rsp = s.regs.rsp-184
  code : readsImage u.mem.read base (text win)
  stack : Saves s u.mem
  effect : Updated s.mem.read u.mem.read (key s) (entropy s)
  frame : ∀ p, outside p (s.regs.rsp.toNat-696) 696 → keyFree s p → u.mem.read p = s.mem.read p

theorem resumed (e : Entry win base s) (h : Entered win base s t) (result : ShaReturn t u) :
    Back win base s u := by
  have lo := e.stackLower
  have postMem := result.2.2.2.2.2.2
  rw [h.dst,h.spNat e] at postMem
  have frame (p : Val) (out : outside p (s.regs.rsp.toNat-696) 696) (sep : keyFree s p) :
      u.mem.read p = s.mem.read p := by
    unfold outside at out
    exact (postMem _ sep (by unfold outside;omega)).trans (h.data.away _ (by unfold outside;omega))
  have safe (i : Nat) (hi : i ≤ 6) :
      u.mem.readSize .q (spillAddress s i) = t.mem.readSize .q (spillAddress s i) := by
    apply read_word_unchanged
    intro j hj
    have num := slotByte e (n:=i) (by omega) hj
    apply postMem
    · apply Classical.byContradiction
      intro hit
      have sep := (e.separate (spillAddress s i + BitVec.ofNat 64 j) (by
        unfold Native.inside
        unfold outside at hit
        omega)).1
      unfold stackFree outside at sep
      omega
    · unfold outside;omega
  refine ⟨result.1.trans h.ret,result.2.2.1,?_,?_,⟨?_,?_⟩,updated h result,frame⟩
  · rw [result.2.1,h.sp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  · apply imageKept e
    intro p sep key
    exact frame p (by unfold stackFree at sep;unfold outside at sep ⊢;omega) key
  · intro i hi
    exact (safe (i+1) hi).trans (h.data.saves.1 i hi)
  · have k := safe 0 (by decide)
    simp [spillAddress] at k
    exact k.trans h.data.saves.2

end Quic.Reseed.X86_64
