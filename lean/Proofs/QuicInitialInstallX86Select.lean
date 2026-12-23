import Proofs.QuicExpandLabelX86If
import Proofs.QuicInitialInstallX86Dispatch
namespace Quic.InitialInstall.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within inside plus Delta)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


open Quic.InstallKeys (Direction)
open Quic.InstallKeys.X86_64 (wordRead)
variable {d : Direction} {done : List UInt8}


def rxChooseLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+47,3,[]⟩,⟨base+50,5,[(.read,s.regs.rbx+16,8)]⟩,⟨base+55,2,[]⟩] ++
  if role (pointers base s) s.mem.read = 0 then [⟨base+57,3,[]⟩] else []

theorem rxChoose (e : Entry os base s) (h : Held base s t done) (len : done.length ≤ 96)
    (pc : t.rip = base+47) (sp : t.regs.rsp = spot s 1936) :
    ∃ u, Path base t (rxChooseLog base s) u ∧ Held base s u done ∧
      u.rip = base+60 ∧ u.regs.rsp = spot s 1936 ∧ u.regs.rsi = source base s .rx := by
  have code := h.stable.code e
  let z47 := t
  have c47 : z47.rip = base+47 := pc
  have p47 := single47 (s:=z47) code c47 h.live
  let z50 := op47 z47
  have c50 : z50.rip = base+50 := by change z47.rip+3 = _;rw [c47,BitVec.add_assoc];rfl
  have p50 := single50 (s:=z50) code c50 h.live
  let z55 := op50 z50
  have c55 : z55.rip = base+55 := by change z50.rip+5 = _;rw [c50,BitVec.add_assoc];rfl
  have conn : z50.regs.rbx = s.regs.rbx := h.conn
  rw [conn] at p50
  have roleEq : z50.mem.readSize .q (z50.regs.rbx+16) = role (pointers base s) s.mem.read := by
    rw [conn,wordRead]
    exact h.data.progress.roleEq e.buffers len
  have flag : Cc.ne.eval z55.flags = decide (role (pointers base s) s.mem.read ≠ 0) := by
    change Cc.ne.eval (Flags.sub .q _ 0 z50.flags) = _
    rw [different,roleEq]
  have p55 := single55 (s:=z55) code c55 h.live
  unfold op55 at p55
  unfold rxChooseLog
  by_cases test : role (pointers base s) s.mem.read = 0
  · rw [flag,if_neg (by simp [test])] at p55
    rw [if_pos test]
    let z57 := {z55 with rip := z55.rip+2#64}
    have c57 : z57.rip = base+57 := by change z55.rip+2 = _;rw [c55,BitVec.add_assoc];rfl
    have p57 := single57 (s:=z57) code c57 h.live
    refine ⟨op57 z57,p47.trans (p50.trans (p55.trans p57)),⟨h.data,h.live,h.df,h.stable,h.conn,h.space,h.client,h.server⟩,?_,sp,?_⟩
    · change z57.rip+3 = _;rw [c57,BitVec.add_assoc];rfl
    · change t.regs.r13 = _
      rw [h.server]
      simp only [source,fromKey,side,Quic.InstallKeys.choose,if_pos test,Quic.InitialDerive.Side.start,spot,plus] <;> rfl
  · have addr : z55.rip+2#64+3 = base+60 := by rw [c55,BitVec.add_assoc,BitVec.add_assoc];rfl
    have valid : canonical (base+60) = true := e.codeValid 60 (by decide)
    rw [flag,if_pos (decide_eq_true test),addr,Cpu.setRipChecked,if_pos valid] at p55
    rw [if_neg test]
    refine ⟨_,p47.trans (p50.trans p55),⟨h.data,h.live,h.df,h.stable,h.conn,h.space,h.client,h.server⟩,rfl,sp,?_⟩
    change t.regs.r12 = _
    rw [h.client]
    simp only [source,fromKey,side,Quic.InstallKeys.choose,if_neg test,Quic.InitialDerive.Side.start,spot,plus] <;> rfl

def rxSelectLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+30,7,[]⟩,⟨base+37,5,[]⟩,⟨base+42,5,[]⟩] ++ rxChooseLog base s ++ [⟨base+60,7,[]⟩,⟨base+67,5,[]⟩]

theorem rxSelect (e : Entry os base s) (h : Ready base s t) :
    ∃ u, Path base t (rxSelectLog base s) u ∧ Aligned base s u [] .rx 72 := by
  have code := h.stable.code e
  let z30 := t
  have c30 : z30.rip = base+30 := h.pc
  have p30 := single30 (s:=z30) code c30 h.live
  let z37 := op30 z30
  have c37 : z37.rip = base+37 := by change z30.rip+7 = _;rw [c30,BitVec.add_assoc];rfl
  have p37 := single37 (s:=z37) code c37 h.live
  let z42 := op37 z37
  have c42 : z42.rip = base+42 := by change z37.rip+5 = _;rw [c37,BitVec.add_assoc];rfl
  have p42 := single42 (s:=z42) code c42 h.live
  let z47 := op42 z42
  have c47 : z47.rip = base+47 := by change z42.rip+5 = _;rw [c42,BitVec.add_assoc];rfl
  have held : Held base s z47 [] := by
    refine ⟨h.data,h.live,h.df,h.stable,h.conn,congrArg (· + 344) h.conn,?_,?_⟩
    · change t.regs.rsp+32 = _;rw [h.sp];exact plus _ 1936 32
    · change t.regs.rsp+80 = _;rw [h.sp];exact plus _ 1936 80
  obtain ⟨z60,path,h,c60,sp,src⟩ := rxChoose e held (by decide) c47 h.sp
  have code := h.stable.code e
  have p60 := single60 (s:=z60) code c60 h.live
  let z67 := op60 z60
  have c67 : z67.rip = base+67 := by change z60.rip+7 = _;rw [c60,BitVec.add_assoc];rfl
  have p67 := single67 (s:=z67) code c67 h.live
  let z72 := op67 z67
  have c72 : z72.rip = base+72 := by change z67.rip+5 = _;rw [c67,BitVec.add_assoc];rfl
  refine ⟨z72,((p30.trans (p37.trans p42)).trans path).trans (p60.trans p67),⟨h.data,h.live,h.df,h.stable,h.conn,h.space,h.client,h.server⟩,c72,sp,src,?_,rfl⟩
  change z60.regs.rbp+272 = _
  rw [h.space];rfl

def txChooseLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+142,3,[]⟩,⟨base+145,5,[(.read,s.regs.rbx+16,8)]⟩,⟨base+150,2,[]⟩] ++
  if role (pointers base s) s.mem.read = 0 then [⟨base+152,3,[]⟩] else []

theorem txChoose (e : Entry os base s) (h : Held base s t done) (len : done.length ≤ 96)
    (pc : t.rip = base+142) (sp : t.regs.rsp = spot s 1936) :
    ∃ u, Path base t (txChooseLog base s) u ∧ Held base s u done ∧
      u.rip = base+155 ∧ u.regs.rsp = spot s 1936 ∧ u.regs.rsi = source base s .tx := by
  have code := h.stable.code e
  let z142 := t
  have c142 : z142.rip = base+142 := pc
  have p142 := single142 (s:=z142) code c142 h.live
  let z145 := op142 z142
  have c145 : z145.rip = base+145 := by change z142.rip+3 = _;rw [c142,BitVec.add_assoc];rfl
  have p145 := single145 (s:=z145) code c145 h.live
  let z150 := op145 z145
  have c150 : z150.rip = base+150 := by change z145.rip+5 = _;rw [c145,BitVec.add_assoc];rfl
  have conn : z145.regs.rbx = s.regs.rbx := h.conn
  rw [conn] at p145
  have roleEq : z145.mem.readSize .q (z145.regs.rbx+16) = role (pointers base s) s.mem.read := by
    rw [conn,wordRead]
    exact h.data.progress.roleEq e.buffers len
  have flag : Cc.ne.eval z150.flags = decide (role (pointers base s) s.mem.read ≠ 0) := by
    change Cc.ne.eval (Flags.sub .q _ 0 z145.flags) = _
    rw [different,roleEq]
  have p150 := single150 (s:=z150) code c150 h.live
  unfold op150 at p150
  unfold txChooseLog
  by_cases test : role (pointers base s) s.mem.read = 0
  · rw [flag,if_neg (by simp [test])] at p150
    rw [if_pos test]
    let z152 := {z150 with rip := z150.rip+2#64}
    have c152 : z152.rip = base+152 := by change z150.rip+2 = _;rw [c150,BitVec.add_assoc];rfl
    have p152 := single152 (s:=z152) code c152 h.live
    refine ⟨op152 z152,p142.trans (p145.trans (p150.trans p152)),⟨h.data,h.live,h.df,h.stable,h.conn,h.space,h.client,h.server⟩,?_,sp,?_⟩
    · change z152.rip+3 = _;rw [c152,BitVec.add_assoc];rfl
    · change t.regs.r12 = _
      rw [h.client]
      simp only [source,fromKey,side,Quic.InstallKeys.choose,if_pos test,Quic.InitialDerive.Side.start,spot,plus] <;> rfl
  · have addr : z150.rip+2#64+3 = base+155 := by rw [c150,BitVec.add_assoc,BitVec.add_assoc];rfl
    have valid : canonical (base+155) = true := e.codeValid 155 (by decide)
    rw [flag,if_pos (decide_eq_true test),addr,Cpu.setRipChecked,if_pos valid] at p150
    rw [if_neg test]
    refine ⟨_,p142.trans (p145.trans p150),⟨h.data,h.live,h.df,h.stable,h.conn,h.space,h.client,h.server⟩,rfl,sp,?_⟩
    change t.regs.r13 = _
    rw [h.server]
    simp only [source,fromKey,side,Quic.InstallKeys.choose,if_neg test,Quic.InitialDerive.Side.start,spot,plus] <;> rfl

def txSelectLog (base : Val) (s : Cpu) : List Event :=
  txChooseLog base s ++ [⟨base+155,7,[]⟩,⟨base+162,5,[]⟩]

theorem txSelect (e : Entry os base s) (h : Held base s t done) (len : done.length ≤ 96)
    (pc : t.rip = base+142) (sp : t.regs.rsp = spot s 1936) :
    ∃ u, Path base t (txSelectLog base s) u ∧ Aligned base s u done .tx 167 := by
  obtain ⟨z155,path,h,c155,sp,src⟩ := txChoose e h len pc sp
  have code := h.stable.code e
  have p155 := single155 (s:=z155) code c155 h.live
  let z162 := op155 z155
  have c162 : z162.rip = base+162 := by change z155.rip+7 = _;rw [c155,BitVec.add_assoc];rfl
  have p162 := single162 (s:=z162) code c162 h.live
  let z167 := op162 z162
  have c167 : z167.rip = base+167 := by change z162.rip+5 = _;rw [c162,BitVec.add_assoc];rfl
  refine ⟨z167,(path).trans (p155.trans p162),⟨h.data,h.live,h.df,h.stable,h.conn,h.space,h.client,h.server⟩,c167,sp,src,?_,rfl⟩
  change z155.regs.rbp+320 = _
  rw [h.space];rfl
end Quic.InitialInstall.X86_64
