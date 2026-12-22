import Proofs.QuicInitialDeriveX86Dispatch

namespace Quic.InitialDerive.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within Delta inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


theorem Kept.word (h : Kept s m l) (lo : 1568 ≤ i) (hi : i+8 ≤ 1664) :
    l.readSize .q (spot s i) = m.readSize .q (spot s i) := by
  apply read_word_unchanged
  intro j hj
  change l.read (atByte (spot s i) j) = m.read (atByte (spot s i) j)
  unfold spot
  rw [plus]
  exact h _ (by omega) (by omega)

theorem Kept.header (h : Kept s m l) (lo : 1568 ≤ i) (hi : i+24 ≤ 1664)
    (hd : Header (m.readSize .q) (spot s i) n) :
    Header (l.readSize .q) (spot s i) n := by
  apply hd.keep
  intro j hj
  unfold spot
  rw [plus]
  exact h.word (by omega) (by omega)

theorem Kept.salt (h : Kept s m l)
    (d : Staged (m.readSize .q) m.read (spot s 1568) InitialDerive.salt) :
    Staged (l.readSize .q) l.read (spot s 1568) InitialDerive.salt := by
  apply d.keep
  · intro j hj
    unfold spot
    rw [plus]
    exact h.word (by omega) (by omega)
  · intro j hj
    change j < 20 at hj
    unfold spot
    rw [plus]
    exact h _ (by omega) (by omega)

def saltArgsLog (base : Val) : List Event :=
  [⟨base+54,5,[]⟩,⟨base+59,7,[]⟩,⟨base+66,5,[]⟩]

theorem saltArgs (e : Entry os base s) (h : At base s t 54) :
    ∃ u, Path base t (saltArgsLog base) u ∧
      Aligned base s u (base+3952) 71 1592 20 ∧ u.mem = t.mem := by
  have code := h.fixed.code e
  have pc54 : t.rip = base+54 := h.pc
  have p54 := single54 (s:=t) code pc54 h.live
  let z59 := op54 t
  have pc59 : z59.rip = base+59 := by
    change t.rip+5 = _
    rw [pc54,BitVec.add_assoc];rfl
  have p59 := single59 (s:=z59) code pc59 h.live
  let z66 := op59 z59
  have pc66 : z66.rip = base+66 := by
    change z59.rip+7 = _
    rw [pc59,BitVec.add_assoc];rfl
  have p66 := single66 (s:=z66) code pc66 h.live
  let z71 := op66 z66
  have pc71 : z71.rip = base+71 := by
    change z66.rip+5 = _
    rw [pc66,BitVec.add_assoc];rfl
  refine ⟨z71,p54.trans (p59.trans p66),⟨⟨pc71,h.live,h.df,h.sp,h.size,h.dst,h.cid,h.fixed⟩,?_,?_,rfl⟩,rfl⟩
  · change z59.rip+7+3886 = _
    rw [pc59,BitVec.add_assoc,BitVec.add_assoc];rfl
  · change t.regs.rsp+56 = _
    rw [h.sp];exact plus _ 1536 56

def beforeSalt (base : Val) (s : Cpu) :=
  initLog base s ++ (saltArgsLog base ++ (saltAlignLog base ++ saltStoreLog base s))

theorem saltCall (e : Entry os base s) (r : CopyCode base s) :
    ∃ t u, Path base s (beforeSalt base s) t ∧
      Quic.Copy.X86_64.Executes (copyPC base) (copyLog base s (base+3952) 1592 20) t u ∧
      At base s u 115 ∧ Staged (u.mem.readSize .q) u.mem.read (spot s 1568) salt := by
  obtain ⟨a,path,ha,header⟩ := initSalt e
  obtain ⟨b,p,hb,mb⟩ := saltArgs e ha
  obtain ⟨c,q,hc,mc⟩ := saltAlign hb e ⟨e.stack.mod8 (by decide) (by decide),e.poolAligned⟩
  obtain ⟨t,z,h,kept⟩ := hc.saltPush e r.target
  have span : Quic.ExpandLabel.Span (bottom s) 1936 (base+3952) 20 :=
    ⟨Nat.le_trans (Nat.add_le_add_left (by decide : 20 ≤ 60) _) e.buffers.pool.bound,
      fun a hi => e.buffers.pool.apart _ ⟨hi.1,Nat.lt_of_lt_of_le hi.2 (Nat.add_le_add_left (by decide : 20 ≤ 60) _)⟩⟩
  obtain ⟨u,call,atU,d,bytes⟩ := h.run e r span e.poolAligned (by decide) (by decide) (by decide) (by decide)
  rw [mc,mb] at kept
  have hd := kept.header (by decide) (by decide) header
  refine ⟨t,u,path.trans (p.trans (q.trans z)),call,atU,Staged.fromCopy
    (headerKept e d (by decide) (by decide) (by decide) hd) ?_ (saltBytes e.literal)⟩
  intro j hj
  rw [← plus _ 24 j,show atByte (spot s 1568) 24 = spot s 1592 from plus _ _ _]
  exact bytes j hj

#print axioms saltCall
end Quic.InitialDerive.X86_64
