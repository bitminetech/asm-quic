import Proofs.QuicFinishedMacX86Hash

namespace Quic.FinishedMac.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.FinishedMac.Registered
open Quic.HkdfExtract (atByte within Delta inside plus Header)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

variable {link : LinkProfile}

open Quic.ExpandLabel (collect_eq)
open Quic.MessageHash (matches_collect payload)

def Saves (s : Cpu) (m : Mem) :=
  ∀ i, 1768 ≤ i → i < 1824 → m.read (spot s i) = (spills s 6).read (spot s i)

structure Resident (base : Val) (s : Cpu) (m : Mem) : Prop where
  saves : Saves s m
  headers : Headers s m
  result : Hashed (bottom s) 1824 (pointers base s) (count s) s.mem.read m.read

structure Ready (base : Val) (s t : Cpu) (n : Nat) : Prop where
  pc : t.rip = atByte base n
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spot s 1440
  dst : t.regs.r13 = s.regs.rsi
  tls : t.regs.rbp = s.regs.rbp
  data : Resident base s t.mem

theorem Entry.noDigest (e : Entry os base s) (hit : within (bottom s) 1824 a) :
    ¬within (s.regs.rbp+616) 32 a := by
  intro h
  apply e.buffers.tls.apart a _ hit
  change within s.regs.rbp 8168 a
  have fit : s.regs.rbp.toNat+8168 ≤ 2^64 := e.buffers.tls.bound
  have eq : (s.regs.rbp+616).toNat = s.regs.rbp.toNat+616 := by
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt]
    · rfl
    · change s.regs.rbp.toNat+616 < 2^64
      omega
  rw [within,eq] at h
  unfold within
  omega

theorem Resident.code (h : Resident base s m) (e : Entry os base s) :
    readsImage m.read base (x86Image (win os)) := by
  intro i hi
  have f := e.codeSeparate i (by rwa [imageLength] at hi)
  exact (h.result.frame _ (e.off.mp f.1) f.2.1).trans (e.code _ hi)

theorem ForHash.resume (h : ForHash base s t) (e : Entry os base s) {pre body post}
    (run : Native.Run link (hashPC base) t u pre body post) : Ready base s u 118 := by
  have df := Quic.MessageHash.X86_64.direction run
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,pc,sp,live,_,nv,out,frame⟩ := run
  rw [h.arg] at out frame
  have pos : t.regs.rsp.toNat = (bottom s).toNat + 1432 := by
    rw [h.sp,spot,e.stack.index (by decide)]
  have stack (k : Nat) (lo : 1440 ≤ k) (hi : k < 1824) :
      u.mem.read (spot s k) = t.mem.read (spot s k) := by
    have loc := e.stack.index hi
    have away := e.noDigest (a:=spot s k) (inside e.stack.fits hi)
    apply frame
    · unfold within at away
      unfold outside
      omega
    · unfold outside spot
      omega
  have hdr {k : Nat} (a : 1440 ≤ k) (b : k+24 ≤ 1824)
      (hd : Header (t.mem.readSize .q) (spot s k)) : Header (u.mem.readSize .q) (spot s k) := by
    apply hd.keep
    intro q hq
    apply read_word_unchanged
    intro j hj
    change u.mem.read (atByte (atByte (spot s k) (8*q)) j) = t.mem.read (atByte (atByte (spot s k) (8*q)) j)
    unfold spot
    rw [plus,plus]
    exact stack _ (by omega) (by omega)
  refine ⟨pc.trans h.ret,live,df.trans h.df,?_,(congrArg (fun v => v.2.2.2.1) nv).trans h.dst,
    (congrArg (fun v => v.2.1) nv).trans h.tls,?_,
    ⟨hdr (by decide) (by decide) h.headers.salt,hdr (by decide) (by decide) h.headers.ikm⟩,
    hashed e.buffers e.length h.result ?_ ?_ ?_⟩
  · rw [sp,h.sp]
    exact plus _ 1432 8
  · intro i lo hi
    exact (stack _ (by omega) hi).trans (Delta.kept h.fixed e.stack (by decide) hi (by omega))
  · apply matches_collect (n:=32)
    apply out.trans
    have len := h.length e
    rw [Native.countAt,h.arg] at len
    rw [Quic.TlsHash.X86_64.digest,len,BitVec.add_assoc]
    rfl
  · apply collect_eq
    intro i hi
    change u.mem.read (atByte (spot s 1496) i) = t.mem.read (atByte (spot s 1496) i)
    unfold spot
    rw [plus]
    exact stack _ (by omega) (by omega)
  · intro a away d
    change ¬within (s.regs.rbp+616) 32 a at d
    unfold within at d away
    apply frame <;> unfold outside <;> omega

#print axioms ForHash.resume

end Quic.FinishedMac.X86_64
