import Proofs.QuicSendVNX86Lead
import Proofs.QuicMessageHashX86Rep
namespace Quic.SendVN.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.SendVN.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}


open Quic.MessageHash.X86_64 (repeatStep emptyStep moveByte)

variable {src : Val} {n pc : Nat} {xs : List UInt8}

def moveLog (base src dst : Val) (pc i : Nat) : Event :=
  ⟨offset base pc,2,[(.read,offset src i,1),(.write,offset dst i,1)]⟩

structure Moving (base : Val) (s t : Cpu) (pc : Nat) (src : Val)
    (k n i : Nat) (xs : List UInt8) : Prop where
  atSite : At base s t pc (changed s)
  srcReg : t.regs.rsi = offset src i
  dstReg : t.regs.rdi = offset (offset (data s).slot (64+k)) i
  left : t.regs.rcx = BitVec.ofNat 64 (n-i)
  part : Payload s t.mem (k+i) (xs ++ collect s.mem.read src i)

theorem moveSite (site : pc = 281 ∨ pc = 350) :
    pc ∈ x86Sites ∧ decode ((x86Image.drop pc).take (width pc)) = some moveByte := by
  rcases site with rfl|rfl
  · exact ⟨by decide +kernel,dec281⟩
  · exact ⟨by decide +kernel,dec350⟩

theorem moveOne (e : Entry os base s) (site : pc = 281 ∨ pc = 350)
    (g : Range s src (64+k) n) (h : Moving base s t pc src k n i xs) (fit : i < n) :
    ∃ v, Path base t [moveLog base src (offset (data s).slot (64+k)) pc i] v ∧
      Moving base s v pc src k n (i+1) xs := by
  have r := h.atSite
  have small := g.count
  have nz : t.regs.rcx ≠ 0 := by
    rw [h.left]
    intro eq
    have l := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at l
    change n-i=0 at l
    omega
  obtain ⟨atPC,decoder⟩ := moveSite site
  have path := one (r.ready.stable.code e) atPC r.pc r.live decoder (repeatStep t r.live r.df nz)
  have log : observe t moveByte = moveLog base src (offset (data s).slot (64+k)) pc i := by
    unfold observe moveByte
    simp only [r.pc,if_neg nz,h.srcReg,h.dstReg]
    rfl
  rw [log] at path
  have same := r.ready.stable.clearRead e (g.source.get i fit).1
  have bound : k+i+1 ≤ packetSize (data s).d (data s).s := by
    have lim := g.stop
    unfold Layout.bodyEnd at lim;omega
  have store := r.ready.emitByte e h.part bound ((s.mem.read (offset src i)).setWidth 64)
  dsimp only at store
  have dst : t.regs.rdi = offset (data s).slot (64+(k+i)) := by
    rw [h.dstReg,plus,Nat.add_assoc]
  have mem : t.mem.write t.regs.rdi (t.mem.read t.regs.rsi) =
      t.mem.writeSize .b (offset (data s).slot (64+(k+i))) ((s.mem.read (offset src i)).setWidth 64) := by
    rw [dst,h.srcReg,same]
    simp [Mem.writeSize,Size.bytes,Mem.writeN]
  refine ⟨_,path,⟨r.pc,r.live,r.df,r.sp,r.bp,r.event,r.size,r.scratch,r.node,?_⟩,?_,?_,?_,?_⟩
  · dsimp only
    rw [mem];exact store.1
  · change t.regs.rsi+1 = _
    rw [h.srcReg];exact plus _ _ 1
  · change t.regs.rdi+1 = _
    rw [h.dstReg];exact plus _ _ 1
  · change t.regs.rcx-1 = _
    rw [h.left,show n-i = n-(i+1)+1 by omega,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ (BitVec.ofNat 64 1)
  · dsimp only
    rw [mem,join _ _ i 1,first _ _ 0,← List.append_assoc]
    simpa [collect,Nat.add_assoc] using store.2

theorem movePrefix (e : Entry os base s) (site : pc = 281 ∨ pc = 350)
    (g : Range s src (64+k) n) (h : Moving base s t pc src k n 0 xs) (fit : i ≤ n) :
    ∃ v, Path base t ((List.range i).map (moveLog base src (offset (data s).slot (64+k)) pc)) v ∧
      Moving base s v pc src k n i xs := by
  induction i with
  | zero => exact ⟨t,.done _,h⟩
  | succ i ih =>
    obtain ⟨mid,p,next⟩ := ih (by omega)
    obtain ⟨v,q,last⟩ := moveOne e site g next fit
    rw [List.range_succ,List.map_append]
    exact ⟨v,p.trans q,last⟩

def repLog (base src dst : Val) (pc n : Nat) :=
  (List.range n).map (moveLog base src dst pc) ++ [⟨offset base pc,2,[]⟩]

theorem moveAll (e : Entry os base s) (site : pc = 281 ∨ pc = 350)
    (g : Range s src (64+k) n) (r : At base s t pc (changed s))
    (source : t.regs.rsi = src) (dest : t.regs.rdi = offset (data s).slot (64+k))
    (amt : t.regs.rcx = BitVec.ofNat 64 n) (part : Payload s t.mem k xs) :
    ∃ u, Path base t (repLog base src (offset (data s).slot (64+k)) pc n) u ∧
      At base s u (pc+2) (changed s) ∧ u.regs.rdi = offset (offset (data s).slot (64+k)) n ∧
      Payload s u.mem (k+n) (xs ++ collect s.mem.read src n) := by
  have h : Moving base s t pc src k n 0 xs :=
    ⟨r,by simpa [offset] using source,by simpa [offset] using dest,amt,by simpa [collect] using part⟩
  obtain ⟨mid,p,f⟩ := movePrefix e site g h (Nat.le_refl n)
  have q := f.atSite
  have zero : mid.regs.rcx = 0 := by rw [f.left,Nat.sub_self];rfl
  obtain ⟨atPC,decoder⟩ := moveSite site
  have path := one (q.ready.stable.code e) atPC q.pc q.live decoder (emptyStep mid q.live zero)
  have log : observe mid moveByte = ⟨offset base pc,2,[]⟩ := by
    unfold observe moveByte
    simp only [q.pc,if_pos zero]
  rw [log] at path
  refine ⟨_,p.trans path,⟨?_,q.live,q.df,q.sp,q.bp,q.event,q.size,q.scratch,q.node,q.ready⟩,f.dstReg,f.part⟩
  change mid.rip+2 = _
  rw [q.pc];exact plus _ _ 2

#print axioms moveAll
end Quic.SendVN.X86_64
