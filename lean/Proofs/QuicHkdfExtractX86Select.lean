import Proofs.QuicHkdfExtractX86Words

namespace Quic.HkdfExtract.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.HkdfExtract.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

def bytesLog219 (base : Val) (s : Cpu) (src : Val) : List Event :=
  [⟨base+219,3,[]⟩] ++ repLog base src (spot s 904) 222 ++ [⟨base+224,3,[]⟩]

theorem bytes219 (e : Entry os base s) (arm : Armed base s t src 904 219)
    (hd : Headers s t.mem) (g : Source (bottom s) 1232 src) (ne : src ≠ 0) :
    ∃ u, Path base t (bytesLog219 base s src) u ∧ Ready base s t u src 904 960 227 := by
  have h := arm.atSite
  have pc : t.rip = base+219 := h.pc
  have start := single219 (h.fixed.code e) pc h.live
  have a : At base s (op219 t) 222 := by
    refine ⟨?_,h.live,h.df,h.sp,h.salt,h.ikm,h.dst,h.fixed⟩
    change t.rip+3 = _
    rw [pc,BitVec.add_assoc];rfl
  obtain ⟨mid,ran,r,d,f⟩ := moveAll (k:=904) e (by decide) g ne (by decide) a
    arm.source arm.dest arm.amount
  have here : mid.rip = base+224 := r.pc
  have last := single224 (r.fixed.code e) here r.live
  refine ⟨_,(start.trans ran).trans last,⟨?_,r.live,r.df,r.sp,r.salt,r.ikm,r.dst,r.fixed⟩,
    hd.keep e d (by decide) (by decide) (by decide),f,
    d.payload (k:=960) e.area.stack (by decide) (by decide) (by decide)⟩
  change mid.rip+3 = _
  rw [here,BitVec.add_assoc];rfl

def selectLog139 (base : Val) (s : Cpu) : List Segment :=
  [.body (testLog139 base)] ++
    if s.regs.rdi = 0 then [] else
      [.body (checkLog144 base)] ++
        if s.regs.rdi.toNat%8 = 0 then wordsLog168 base s s.regs.rdi
        else [.body (bytesLog219 base s s.regs.rdi)]

theorem select139 (e : Entry os base s) (h : At base s t 139)
    (hd : Headers s t.mem) (clear : Cleared s t.mem 904) :
    ∃ u, Outer base t (selectLog139 base s) u ∧ Ready base s t u s.regs.rdi 904 960 227 := by
  unfold selectLog139
  split
  next null =>
    obtain ⟨u,path,a,same⟩ := test139Null e h null
    refine ⟨u,.cons (.body path) (.done _),a,?_,?_,?_⟩
    · rw [same];exact hd
    · rw [same];exact Filled.zero null clear
    · rw [same];exact fun _ _ => rfl
  next ne =>
    obtain ⟨v,path,a,same⟩ := test139Present e h ne
    split
    next al =>
      obtain ⟨z,check,b,equal⟩ := check144Words e a al
      have id : z.mem = t.mem := equal.trans same
      obtain ⟨u,run,r⟩ := words168 e b (by rw [id];exact hd) e.buffers.salt ne al
      refine ⟨u,.cons (.body path) (.cons (.body check) run),r.atSite,r.headers,r.payload,?_⟩
      rw [← id];exact r.preserved
    next al =>
      obtain ⟨z,check,b,equal⟩ := check144Bytes e a al
      have id : z.mem = t.mem := equal.trans same
      obtain ⟨u,run,r⟩ := bytes219 e b (by rw [id];exact hd) e.buffers.salt ne
      refine ⟨u,.cons (.body path) (.cons (.body check) (.cons (.body run) (.done _))),
        r.atSite,r.headers,r.payload,?_⟩
      rw [← id];exact r.preserved

def bytesLog307 (base : Val) (s : Cpu) (src : Val) : List Event :=
  [⟨base+307,3,[]⟩] ++ repLog base src (spot s 960) 310 ++ [⟨base+312,3,[]⟩]

theorem bytes307 (e : Entry os base s) (arm : Armed base s t src 960 307)
    (hd : Headers s t.mem) (g : Source (bottom s) 1232 src) (ne : src ≠ 0) :
    ∃ u, Path base t (bytesLog307 base s src) u ∧ Ready base s t u src 960 904 315 := by
  have h := arm.atSite
  have pc : t.rip = base+307 := h.pc
  have start := single307 (h.fixed.code e) pc h.live
  have a : At base s (op307 t) 310 := by
    refine ⟨?_,h.live,h.df,h.sp,h.salt,h.ikm,h.dst,h.fixed⟩
    change t.rip+3 = _
    rw [pc,BitVec.add_assoc];rfl
  obtain ⟨mid,ran,r,d,f⟩ := moveAll (k:=960) e (by decide) g ne (by decide) a
    arm.source arm.dest arm.amount
  have here : mid.rip = base+312 := r.pc
  have last := single312 (r.fixed.code e) here r.live
  refine ⟨_,(start.trans ran).trans last,⟨?_,r.live,r.df,r.sp,r.salt,r.ikm,r.dst,r.fixed⟩,
    hd.keep e d (by decide) (by decide) (by decide),f,
    d.payload (k:=904) e.area.stack (by decide) (by decide) (by decide)⟩
  change mid.rip+3 = _
  rw [here,BitVec.add_assoc];rfl

def selectLog227 (base : Val) (s : Cpu) : List Segment :=
  [.body (testLog227 base)] ++
    if s.regs.rsi = 0 then [] else
      [.body (checkLog232 base)] ++
        if s.regs.rsi.toNat%8 = 0 then wordsLog256 base s s.regs.rsi
        else [.body (bytesLog307 base s s.regs.rsi)]

theorem select227 (e : Entry os base s) (h : At base s t 227)
    (hd : Headers s t.mem) (clear : Cleared s t.mem 960) :
    ∃ u, Outer base t (selectLog227 base s) u ∧ Ready base s t u s.regs.rsi 960 904 315 := by
  unfold selectLog227
  split
  next null =>
    obtain ⟨u,path,a,same⟩ := test227Null e h null
    refine ⟨u,.cons (.body path) (.done _),a,?_,?_,?_⟩
    · rw [same];exact hd
    · rw [same];exact Filled.zero null clear
    · rw [same];exact fun _ _ => rfl
  next ne =>
    obtain ⟨v,path,a,same⟩ := test227Present e h ne
    split
    next al =>
      obtain ⟨z,check,b,equal⟩ := check232Words e a al
      have id : z.mem = t.mem := equal.trans same
      obtain ⟨u,run,r⟩ := words256 e b (by rw [id];exact hd) e.buffers.ikm ne al
      refine ⟨u,.cons (.body path) (.cons (.body check) run),r.atSite,r.headers,r.payload,?_⟩
      rw [← id];exact r.preserved
    next al =>
      obtain ⟨z,check,b,equal⟩ := check232Bytes e a al
      have id : z.mem = t.mem := equal.trans same
      obtain ⟨u,run,r⟩ := bytes307 e b (by rw [id];exact hd) e.buffers.ikm ne
      refine ⟨u,.cons (.body path) (.cons (.body check) (.cons (.body run) (.done _))),
        r.atSite,r.headers,r.payload,?_⟩
      rw [← id];exact r.preserved

#print axioms select139
#print axioms select227
end Quic.HkdfExtract.X86_64
