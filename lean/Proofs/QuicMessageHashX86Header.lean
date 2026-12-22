import Proofs.QuicMessageHashX86Scalar

namespace Quic.MessageHash.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {link : LinkProfile} {base : Val} {s t u : Cpu} {a : Val}


theorem byteRead (m : Mem) (v q : Val) (value : BitVec 8) :
    (m.write v value).read q = if q = v then value else m.read q := by
  by_cases h : q = v
  · subst q; simp [Mem.write,Mem.read]
  · simp [Mem.write,Mem.read,h,Ne.symm h]

theorem writeOne {k : Nat} {v : BitVec 8} {m : Mem}
    (h : Progress (tls s) (transcript s) u.mem.read m.read k) (fit : k < 36)
    (byte : v = (replace (transcript s))[k]!.toBitVec) :
    Progress (tls s) (transcript s) u.mem.read (m.write (offset (tls s) (728+k)) v).read (k+1) := by
  apply h.one fit
  · intro p hp; rw [byteRead,if_neg hp]
  · rw [byteRead,if_pos rfl,byte]

theorem awayRegion {p : Val} (e : Entry link base s) (free : tlsFree s p)
    {k n : Nat} (fit : k+n ≤ 8168) : ¬region (tls s) k n p := by
  rintro ⟨i,hi,rfl⟩
  unfold tlsFree outside at free
  rw [tlsNat e (by omega)] at free
  omega

theorem imageDuring (e : Entry link base s) (r : Resumed base s u) {k : Nat}
    (h : Progress (tls s) (transcript s) u.mem.read t.mem.read k) (fit : k ≤ 36) :
    readsImage t.mem.read base x86Image := by
  apply imageKept e
  intro p free other
  exact (h.frame p (awayRegion e other (by omega))).trans (r.frame p free (awayRegion e other (by decide)))

def headerLog (base a : Val) : List Event :=
  [⟨base+22,7,[(.write,a+728,1)]⟩,⟨base+29,7,[(.write,a+729,1)]⟩,
   ⟨base+36,7,[(.write,a+730,1)]⟩,⟨base+43,7,[(.write,a+731,1)]⟩]

def headerState (u : Cpu) := op43 (op36 (op29 (op22 u)))

theorem headerPath (e : Entry link base s) (r : Resumed base s u) :
    Path base u (headerLog base (tls s)) (headerState u) ∧
    Progress (tls s) (transcript s) u.mem.read (headerState u).mem.read 4 ∧
    (headerState u).rip = base+50 := by
  have p0 : Progress (tls s) (transcript s) u.mem.read u.mem.read 0 := beginCopy r.source
  have pc0 := r.pc
  have bp : u.regs.rbp = tls s := r.bp
  have h0 := single22 (s:=u) (imageDuring (t:=u) e r p0 (by decide)) pc0 r.running
  let t1 := op22 u
  have p1 : Progress (tls s) (transcript s) u.mem.read t1.mem.read 1 := by
    change Progress _ _ _ (u.mem.write (u.regs.rbp+728) 254).read _
    rw [bp]
    exact writeOne p0 (by decide) rfl
  have pc1 : t1.rip = base+29 := by
    change u.rip + 7 = _
    rw [pc0,BitVec.add_assoc];rfl
  change Path base _ [⟨_,_,[(.write,tls u+728,1)]⟩] _ at h0
  rw [r.bp] at h0
  have h1 := single29 (s:=t1) (imageDuring (t:=t1) e r p1 (by decide)) pc1 r.running
  let t2 := op29 t1
  have p2 : Progress (tls s) (transcript s) u.mem.read t2.mem.read 2 := by
    change Progress _ _ _ (t1.mem.write (u.regs.rbp+729) 0).read _
    rw [bp]
    exact writeOne p1 (by decide) rfl
  have pc2 : t2.rip = base+36 := by
    change t1.rip + 7 = _
    rw [pc1,BitVec.add_assoc];rfl
  change Path base _ [⟨_,_,[(.write,tls u+729,1)]⟩] _ at h1
  rw [r.bp] at h1
  have h2 := single36 (s:=t2) (imageDuring (t:=t2) e r p2 (by decide)) pc2 r.running
  let t3 := op36 t2
  have p3 : Progress (tls s) (transcript s) u.mem.read t3.mem.read 3 := by
    change Progress _ _ _ (t2.mem.write (u.regs.rbp+730) 0).read _
    rw [bp]
    exact writeOne p2 (by decide) rfl
  have pc3 : t3.rip = base+43 := by
    change t2.rip + 7 = _
    rw [pc2,BitVec.add_assoc];rfl
  change Path base _ [⟨_,_,[(.write,tls u+730,1)]⟩] _ at h2
  rw [r.bp] at h2
  have h3 := single43 (s:=t3) (imageDuring (t:=t3) e r p3 (by decide)) pc3 r.running
  let t4 := op43 t3
  have p4 : Progress (tls s) (transcript s) u.mem.read t4.mem.read 4 := by
    change Progress _ _ _ (t3.mem.write (u.regs.rbp+731) 32).read _
    rw [bp]
    exact writeOne p3 (by decide) rfl
  have pc4 : t4.rip = base+50 := by
    change t3.rip + 7 = _
    rw [pc3,BitVec.add_assoc];rfl
  change Path base _ [⟨_,_,[(.write,tls u+731,1)]⟩] _ at h3
  rw [r.bp] at h3
  exact ⟨h0.trans (h1.trans (h2.trans h3)),p4,pc4⟩

#print axioms headerPath
end Quic.MessageHash.X86_64
